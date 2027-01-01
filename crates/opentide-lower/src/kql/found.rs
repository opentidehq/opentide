//! `has_any` and `has_all` of texts that the query writes (#5243): the one test that the
//! lowering makes of all of them says what KQL's `has` of each says, joined.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, test};
use opentide_semantics::truth::{Truth as Said, all, any};
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::{Case as MeansCase, Word as _};
use vstd::prelude::*;
use vstd::utf8::is_ascii_chars;

use super::compared::lemma_yes;
use super::listed::{
    are_texts, are_worth, come_as, is_list, lemma_all_stop, lemma_all_values, lemma_members_as,
    lemma_texts_stand, lemma_tried_list, lemma_worth_as, list_of, member_as, members_as,
    texts_come, written_as,
};
use super::meaning::Asked;
use super::meaning::texts::{
    Looked, Member, among, has_member, listed_members, of_members, on_text as on_text_may,
};
use super::meaning::values::{asks, converted as value_converted, read_constant};
use super::own::constant_in;
use super::searched::{TextOp, lemma_text_close, negated_as, text_shape, texts_only};
use super::types::Type;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, dressed, each, lemma_plain_options, lemma_test, put_in, says, says_term,
};
use crate::profile::RowsSay;
use crate::told::exact::{May, all_of, any_of, drawn, joined_all, joined_any, may_be};
use crate::told::outcomes::drafts::{lemma_test_may_be, lemma_wider_may_be, reads_test};
use crate::told::outcomes::{self, Comes, compared, just, tried, worth_any};
use crate::words::{Quantor, Truth, WordPart};

verus! {

/// Whether each text is one that a search is said of: of ASCII, and not empty.
pub(super) open spec fn are_plain(ss: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> is_ascii_chars(#[trigger] ss[i]) && ss[i].len() > 0
}

/// Whether a value is such a text.
pub(super) open spec fn is_plain_text(v: Value) -> bool {
    v matches Value::Str(s) && is_ascii_chars(s) && s.len() > 0
}

/// Whether a constant is such a text, or a list of some and nothing else.
pub(super) open spec fn writes_plain(c: Option<Value>) -> bool {
    match c {
        Some(Value::List(all)) => all.len() > 0 && forall|i: int|
            0 <= i < all.len() ==> is_plain_text(#[trigger] all[i]),
        Some(v) => is_plain_text(v),
        None => false,
    }
}

/// Whether each value is written as such a text, or as a list of them.
pub(super) open spec fn all_plain_texts(values: Seq<Term>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> writes_plain(constant_in(#[trigger] values[i]))
}

/// The operator of how many of the texts have to be found.
pub(super) open spec fn quantor_named(how: Quantor) -> Text {
    if how is Any {
        "has_any"@
    } else {
        "has_all"@
    }
}

/// What `s has_any ("…", "…")` and `has_all` may give, of a tested text with the outcomes `a`,
/// whose constant is `lc`: the meaning's `among`.
pub(super) open spec fn found_texts(
    q: Asked,
    how: Quantor,
    a: Comes,
    lc: Option<Value>,
    ty: Type,
    ss: Seq<Text>,
) -> May {
    among(
        q,
        quantor_named(how),
        a,
        Type::Str,
        lc,
        listed_members(come_as(ty, ss), written_as(ty, ss)),
    )
}

/// Whether nothing is known of a tested `string` while translating: it is no row, and no text
/// that the query writes.
pub(super) open spec fn is_open_text(tested: (Term, Type)) -> bool {
    &&& tested.1 == Type::Str
    &&& get(tested.0.formal(), "row"@) is None
    &&& constant_in(tested.0) matches Some(c) ==> read_constant(Type::Str, Type::Str, c) is None
}

/// What a search for several texts gives: where the tested value is a `string`, and each text
/// is one that [`are_plain`], the test comes to what KQL says.
#[verifier::opaque]
pub(super) open spec fn found_says(
    rows: RowsSay,
    written: Text,
    tested: (Term, Type),
    values: Seq<(Term, Type)>,
    how: Quantor,
    r: Predicate,
) -> bool {
    !negated_as(written) && is_open_text(tested) && values.len() > 0 ==> forall|
        q: Asked,
        w: World,
        at: Scope,
        a: Comes,
        ss: Seq<Text>,
    |
        #![trigger asks(q, w, at), worth_any(w, tested.0, at, a), are_texts(values, ss)]
        q.rows == rows && asks(q, w, at) && worth_any(w, tested.0, at, a) && are_texts(values, ss)
            && are_worth(w, at, values, ss) && are_plain(ss) && texts_only(a) ==> may_be(
            w,
            r,
            at,
            found_texts(q, how, a, constant_in(tested.0), values[0].1, ss),
        )
}

/// [`found_says`] of one query.
pub(super) proof fn lemma_found_says(
    q: Asked,
    w: World,
    at: Scope,
    written: Text,
    tested: (Term, Type),
    values: Seq<(Term, Type)>,
    how: Quantor,
    r: Predicate,
    a: Comes,
    ss: Seq<Text>,
)
    requires
        found_says(q.rows, written, tested, values, how, r),
        !negated_as(written),
        is_open_text(tested),
        values.len() > 0,
        asks(q, w, at),
        worth_any(w, tested.0, at, a),
        are_texts(values, ss),
        are_worth(w, at, values, ss),
        are_plain(ss),
        texts_only(a),
    ensures
        may_be(w, r, at, found_texts(q, how, a, constant_in(tested.0), values[0].1, ss)),
{
    reveal(found_says);
}

/// Nothing is said of a row, nor of texts of which one is empty or not of ASCII.
pub(super) proof fn lemma_found_unsaid(
    rows: RowsSay,
    written: Text,
    tested: (Term, Type),
    values: Seq<(Term, Type)>,
    texts: Seq<Term>,
    how: Quantor,
    r: Predicate,
)
    requires
        texts.len() == values.len(),
        forall|i: int|
            0 <= i < texts.len() && (values[i].1 == Type::Str || values[i].1 == Type::Dyn)
                ==> #[trigger] texts[i] == values[i].0,
        get(tested.0.formal(), "row"@) is Some || texts.len() == 0 || !all_plain_texts(texts),
    ensures
        found_says(rows, written, tested, values, how, r),
{
    reveal(found_says);
    assert forall|ss: Seq<Text>| #[trigger]
        are_texts(values, ss) && are_plain(ss) implies all_plain_texts(texts) by {
        lemma_plain_written(values, texts, ss);
    }
}

/// The texts that a constant of such texts has are not empty, and there are some.
pub(super) proof fn lemma_plain_told(c: Option<Value>, texts: Seq<&str>)
    requires
        c matches Some(Value::Str(s)) ==> texts.len() == 1 && texts[0]@ == s,
        c matches Some(Value::List(of)) ==> texts.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] == Value::Str(texts[i]@),
    ensures
        writes_plain(c) ==> texts.len() > 0 && forall|k: int|
            0 <= k < texts.len() ==> (#[trigger] texts[k])@.len() > 0 && is_ascii_chars(texts[k]@),
{
    if let Some(Value::List(of)) = c {
        if writes_plain(c) {
            assert forall|k: int| 0 <= k < texts.len() implies (#[trigger] texts[k])@.len() > 0
                && is_ascii_chars(texts[k]@) by {
                assert(is_plain_text(of[k]));
            }
        }
    }
}

/// Texts that the query writes are written so in the terms made of them.
pub(super) proof fn lemma_plain_written(values: Seq<(Term, Type)>, texts: Seq<Term>, ss: Seq<Text>)
    requires
        texts.len() == values.len(),
        forall|i: int|
            0 <= i < texts.len() && (values[i].1 == Type::Str || values[i].1 == Type::Dyn)
                ==> #[trigger] texts[i] == values[i].0,
        are_texts(values, ss),
        are_plain(ss),
    ensures
        all_plain_texts(texts),
        texts =~= values.map_values(|one: (Term, Type)| one.0),
{
    if is_list(values, ss) {
        assert(texts[0] == values[0].0);
        let vs = list_of(ss)->List_0;
        assert forall|i: int| 0 <= i < vs.len() implies is_plain_text(#[trigger] vs[i]) by {
            assert(vs[i] == Value::Str(ss[i]));
        }
    } else {
        assert forall|i: int| 0 <= i < texts.len() implies #[trigger] texts[i] == values[i].0
            && constant_in(texts[i]) == Some(Value::Str(ss[i])) && is_ascii_chars(ss[i])
            && ss[i].len() > 0 by {
            assert(values[i].1 == Type::Str);
        }
    }
}

// ------------------------------------------------------------------ one test of several values
/// The word that `has` looks for.
spec fn whole_word() -> means::Op {
    means::Op::Word(means::Choice::Set("letters_digits"@), means::Choice::Set(WordPart::Whole))
}

/// The test that `has` is of one text.
spec fn has_shape() -> means::Test {
    text_shape(whole_word(), MeansCase::Ascii, Truth::False, false)
}

/// The test that `has_any` or `has_all` is.
spec fn found_shape(how: Quantor) -> means::Test {
    means::Test { matches: means::Choice::Set(how), ..has_shape() }
}

/// What the test of a value for each text alone gives.
spec fn alone(e: Env, own: Map<Text, Text>, v: Value, vs: Seq<Value>) -> Seq<Said> {
    Seq::new(vs.len(), |i: int| test(e, own, has_shape(), v, seq![vs[i]]))
}

/// What a comparison comes to in a test that a missing value fails.
spec fn decided(c: Said) -> Said {
    if c is Unknown {
        Said::False
    } else {
        c
    }
}

/// A test of a text for one text.
proof fn lemma_alone(e: Env, own: Map<Text, Text>, v: Value, s: Value)
    requires
        s is Str,
        one(v) is Str,
    ensures
        test(e, own, has_shape(), v, seq![s]) == decided(compare(e, own, has_shape(), one(v), s)),
{
    reveal(test);
    lemma_texts_stand(seq![s]);
    let c = compare(e, own, has_shape(), one(v), s);
    let against = seq![s];
    let said = against.map_values(|x: Value| compare(e, own, has_shape(), one(v), x));
    assert(said =~= seq![c]);
    assert(seq![c][0] == c);
    assert(any(seq![c]) == c);
}

/// The test of a text for several is `any` or `all` of those for each.
proof fn lemma_test_of_several(e: Env, own: Map<Text, Text>, how: Quantor, v: Value, vs: Seq<Value>)
    requires
        vs.len() > 0,
        forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Str,
        one(v) is Str,
    ensures
        test(e, own, found_shape(how), v, vs) == (if how is Any {
            any(alone(e, own, v, vs))
        } else {
            all(alone(e, own, v, vs))
        }),
{
    reveal(test);
    lemma_texts_stand(vs);
    let each = vs.map_values(|x: Value| compare(e, own, found_shape(how), one(v), x));
    let other = vs.map_values(|x: Value| compare(e, own, has_shape(), one(v), x));
    assert(each =~= other);
    let singles = alone(e, own, v, vs);
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] singles[i] == decided(each[i]) by {
        assert(vs[i] is Str);
        lemma_alone(e, own, v, vs[i]);
    }
    lemma_decided(each, singles);
}

/// Deciding each before they are joined is deciding what they join to.
proof fn lemma_decided(each: Seq<Said>, singles: Seq<Said>)
    requires
        each.len() == singles.len(),
        forall|i: int| 0 <= i < each.len() ==> #[trigger] singles[i] == decided(each[i]),
    ensures
        decided(any(each)) == any(singles),
        decided(all(each)) == all(singles),
{
    assert(!singles.contains(Said::Unknown));
    if each.contains(Said::True) {
        let i = choose|i: int| 0 <= i < each.len() && each[i] == Said::True;
        assert(singles[i] == Said::True);
    } else if singles.contains(Said::True) {
        let i = choose|i: int| 0 <= i < singles.len() && singles[i] == Said::True;
        assert(each[i] == Said::True);
    }
    if each.contains(Said::False) {
        let i = choose|i: int| 0 <= i < each.len() && each[i] == Said::False;
        assert(singles[i] == Said::False);
    } else if each.contains(Said::Unknown) {
        let i = choose|i: int| 0 <= i < each.len() && each[i] == Said::Unknown;
        assert(singles[i] == Said::False);
    } else if singles.contains(Said::False) {
        let i = choose|i: int| 0 <= i < singles.len() && singles[i] == Said::False;
        assert(each[i] == Said::False || each[i] == Said::Unknown);
    }
}

// ------------------------------------------------------------------ the meaning
/// What `has` of each text may give, `any` or `all` of it the operator may.
proof fn lemma_among_found(
    q: Asked,
    how: Quantor,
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
            0 <= i < ss.len() ==> on_text_may(
                q,
                "has"@,
                a,
                Type::Str,
                just(Value::Str(ss[i])),
                Type::Str,
                Some(Value::Str(ss[i])),
            )(#[trigger] fates[i]),
    ensures
        found_texts(q, how, a, lc, ty, ss)(
            if how is Any {
                joined_any(fates)
            } else {
                joined_all(fates)
            },
        ),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("in~");
    reveal_strlit("!in~");
    reveal_strlit("has_any");
    reveal_strlit("has_all");
    let list = members_as(ss, ty);
    let members = listed_members(come_as(ty, ss), written_as(ty, ss));
    lemma_members_as(ty, ss);
    let has = |list: Seq<Member>| list.map_values(|m: Member| has_member(q, a, Type::Str, m));
    let may = has(list);
    assert(drawn(may, fates)) by {
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
            assert(list[i] == member_as(ss[i], ty));
        }
    }
    if how is Any {
        let t = joined_any(fates);
        assert(any_of(may)(t));
        assert(of_members(members, |list: Seq<Member>| any_of(has(list)))(t));
    } else {
        let t = joined_all(fates);
        assert(all_of(may)(t));
        assert(of_members(members, |list: Seq<Member>| all_of(has(list)))(t));
    }
}

/// The test for all of the texts comes to `any` or `all` of the tests for each.
proof fn lemma_tried_several(
    q: Asked,
    how: Quantor,
    a: Comes,
    lc: Option<Value>,
    ty: Type,
    ss: Seq<Text>,
    t: Fate<Said>,
)
    requires
        ty == Type::Str || ty == Type::Dyn,
        ss.len() > 0,
        are_plain(ss),
        texts_only(a),
        tried(q.env, q.own, found_shape(how), a, come_as(ty, ss))(t),
    ensures
        found_texts(q, how, a, lc, ty, ss)(t),
{
    reveal_strlit("has");
    let bs = texts_come(ss);
    if ty != Type::Str {
        lemma_tried_list(q.env, q.own, found_shape(how), a, ss, t);
    }
    let (f, drawn_as) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
        #![trigger a(f), outcomes::drawn(bs, fates)]
        a(f) && outcomes::drawn(bs, fates) && t == compared(
            q.env,
            q.own,
            found_shape(how),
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
        |i: int| compared(q.env, q.own, has_shape(), f, Ok::<Seq<Value>, Stop>(seq![vs[i]])),
    );
    assert(value_converted(q, a, Type::Str, Type::Str) == a);
    assert forall|i: int| 0 <= i < ss.len() implies on_text_may(
        q,
        "has"@,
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
        assert(tried(q.env, q.own, has_shape(), a, b)(fates[i]));
        lemma_has();
        lemma_text_close(
            q,
            "has"@,
            a,
            Type::Str,
            ss[i],
            Looked::Word(WordPart::Whole),
            false,
            false,
            whole_word(),
            MeansCase::Ascii,
            Truth::False,
        );
    }
    lemma_among_found(q, how, a, lc, ty, ss, fates);
    match f {
        Err(stop) => {
            lemma_all_stop(ss.len(), |i: int| fates[i], stop);
        },
        Ok(v) => {
            assert(a(Ok::<Value, Stop>(v)));
            assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] vs[i]) is Str by {}
            lemma_test_of_several(q.env, q.own, how, v, vs);
            lemma_all_values(ss.len(), |i: int| fates[i], alone(q.env, q.own, v, vs));
        },
    }
}

/// `has` looks for a whole word, in any letter case.
proof fn lemma_has()
    ensures
        super::meaning::texts::text_operator("has"@) == Some(
            (Looked::Word(WordPart::Whole), false, false),
        ),
{
    reveal_strlit("=~");
    reveal_strlit("!~");
    reveal_strlit("contains");
    reveal_strlit("like");
    reveal_strlit("!contains");
    reveal_strlit("notcontains");
    reveal_strlit("notlike");
    reveal_strlit("contains_cs");
    reveal_strlit("containscs");
    reveal_strlit("likecs");
    reveal_strlit("!contains_cs");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlikecs");
    reveal_strlit("startswith");
    reveal_strlit("!startswith");
    reveal_strlit("startswith_cs");
    reveal_strlit("!startswith_cs");
    reveal_strlit("endswith");
    reveal_strlit("!endswith");
    reveal_strlit("endswith_cs");
    reveal_strlit("!endswith_cs");
    reveal_strlit("has");
}

// ------------------------------------------------------------------ the test that is made
/// Whether an operator is a whole word, in the letter case of ASCII.
pub(super) open spec fn is_a_word(op: Op) -> bool {
    op matches Op::Word(case, tokenizer, part) && part is Whole && case.formal()
        == MeansCase::Ascii.formal() && tokenizer.formal() == formal::Json::Str("letters_digits"@)
}

/// The test that the lowering makes comes to what KQL says.
pub(super) proof fn lemma_found(
    rows: RowsSay,
    written: Text,
    tested: (Term, Type),
    values: Seq<(Term, Type)>,
    read: Term,
    needles: Seq<Term>,
    how: Quantor,
    op: Op,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    r: Predicate,
)
    requires
        needles.len() == values.len(),
        forall|i: int|
            0 <= i < needles.len() && (values[i].1 == Type::Str || values[i].1 == Type::Dyn)
                ==> #[trigger] needles[i] == values[i].0,
        all_plain_texts(needles) ==> is_a_word(op),
        forall|q: Asked, w: World, at: Scope, a: Comes|
            q.rows == rows && is_open_text(tested) && #[trigger] asks(q, w, at)
                && #[trigger] worth_any(w, tested.0, at, a) ==> worth_any(w, read, at, a),
        compares(first, read.formal(), op, each(needles), Truth::False.formal()),
        put_in(first, "match"@, how.formal(), second),
        dressed(third, second),
        r.formal() == third,
    ensures
        found_says(rows, written, tested, values, how, r),
{
    reveal(found_says);
    assert forall|q: Asked, w: World, at: Scope, a: Comes, ss: Seq<Text>|
        #![trigger asks(q, w, at), worth_any(w, tested.0, at, a), are_texts(values, ss)]
        is_open_text(tested) && values.len() > 0 && q.rows == rows && asks(q, w, at) && worth_any(
            w,
            tested.0,
            at,
            a,
        ) && are_texts(values, ss) && are_worth(w, at, values, ss) && are_plain(ss) && texts_only(
            a,
        ) implies may_be(
        w,
        r,
        at,
        found_texts(q, how, a, constant_in(tested.0), values[0].1, ss),
    ) by {
        lemma_plain_written(values, needles, ss);
        lemma_reads_found(read, needles, how, op, first, second, r);
        let ty = values[0].1;
        let bs = come_as(ty, ss);
        lemma_worth_as(w, at, values, needles, ss);
        let shaped = found_shape(how);
        lemma_test_may_be(w, r, read, needles, shaped, at, a, bs);
        let out = tried(w.env, w.module.tokenizers, shaped, a, bs);
        let may = found_texts(q, how, a, constant_in(tested.0), ty, ss);
        assert forall|t: Fate<Said>| #[trigger] out(t) implies may(t) by {
            lemma_tried_several(q, how, a, constant_in(tested.0), ty, ss, t);
        }
        lemma_wider_may_be(w, r, at, out, may);
    }
}

/// The test is read as its shape.
proof fn lemma_reads_found(
    x: Term,
    ys: Seq<Term>,
    how: Quantor,
    op: Op,
    first: formal::Json,
    second: formal::Json,
    r: Predicate,
)
    requires
        is_a_word(op),
        compares(first, x.formal(), op, each(ys), Truth::False.formal()),
        put_in(first, "match"@, how.formal(), second),
        dressed(r.formal(), second),
    ensures
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> reads_test(p, x, ys, found_shape(how)),
{
    let missing = Truth::False;
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies reads_test(
        p,
        x,
        ys,
        found_shape(how),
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
        reveal_strlit("letters_digits");
        let j = r.formal();
        lemma_plain_options(first, x.formal(), op, each(ys), missing.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {
            assert(get(j, k) == get(second, k));
        }
        assert(get(j, "match"@) == get(second, "match"@));
        assert(get(j, "as"@) == get(second, "as"@));
        assert(get(j, "elements"@) == get(second, "elements"@));
        assert(get(j, "negated"@) == get(second, "negated"@));
        assert(get(j, "both_missing"@) == get(second, "both_missing"@));
        lemma_test(first, j, x.formal(), op, each(ys), missing.formal(), p);
        missing.lemma_reads();
        MeansCase::Ascii.lemma_reads();
        how.lemma_reads();
        WordPart::Whole.lemma_reads();
        lemma_yes();
        let t = p->Test_0;
        let list = each(ys)->List_0;
        assert forall|i: int| 0 <= i < ys.len() implies says_term(
            (#[trigger] ys[i]).formal(),
            t.values[i],
        ) by {
            assert(list[i] == ys[i].formal());
        }
    }
}

/// What the lowering asks of the operator is what it is for these texts.
pub(super) open spec fn finds(op: TextOp, how: Op, texts: Seq<Term>) -> bool {
    op is Listed && all_plain_texts(texts) ==> is_a_word(how)
}

} // verus!
