//! What is read of a test whose options a language leaves open: one of two
//! predicates, terms or options, a test whose way with lists is open, every
//! match of a pattern of RE2, and the words of a row as one text.
//!
//! What is proved: each is read as what it was made of, and has the value or the
//! truth that is stated here in every place of a module.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, captured, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_open_term, lemma_param};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compared_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, joined, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{leaves_of, leaves_under, lemma_one_is_settled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::many::{has_text, lemma_flat, lemma_flattened, lemma_present_has};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_absent, lemma_there, open_json};
#[cfg(verus_keep_ghost)]
use crate::words::{Dialect, Elements};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- One of two
/// One of two predicates tells what the one that is taken tells: of the other
/// nothing is asked.
pub proof fn lemma_open_taken(w: World, open: means::Open<means::Predicate>, at: Scope, holds: bool)
    requires
        open.candidates matches Some(of) && of.len() == 2 && tells(
            w,
            of[if second(w.env, open.id) {
                1int
            } else {
                0int
            }],
            at,
            holds,
        ),
    ensures
        tells(w, means::Predicate::Open(open), at, holds),
{
    reveal(tells);
    broadcast use lemma_open_pred;

    let of = open.candidates->0;
    let n = if second(w.env, open.id) {
        1int
    } else {
        0int
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Open(open),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        assert(pred(w, means::Predicate::Open(open), here) == pred(w, of[n], here));
    }
}

/// The same of two terms.
pub proof fn lemma_open_term_taken(w: World, open: means::Open<means::Term>, at: Scope, v: Value)
    requires
        open.candidates matches Some(of) && of.len() == 2 && gives(
            w,
            of[if second(w.env, open.id) {
                1int
            } else {
                0int
            }],
            at,
            v,
        ),
    ensures
        gives(w, means::Term::Open(open), at, v),
{
    reveal(gives);
    broadcast use lemma_open_term;

    let of = open.candidates->0;
    let n = if second(w.env, open.id) {
        1int
    } else {
        0int
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(
        w,
        means::Term::Open(open),
        here,
    ) matches Ok(u) && u == v) by {
        assert(term(w, means::Term::Open(open), here) == term(w, of[n], here));
    }
}

/// An option that is one of two words is read as that.
pub proof fn lemma_open_option<T: crate::made::Reads>(why: Unknown, a: T, b: T, c: means::Choice<T>)
    requires
        a.formal() is Str,
        b.formal() is Str,
        form::option::<T>(open_json(why, formal::Json::List(seq![a.formal(), b.formal()]))) == Some(
            c,
        ),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                b
            } else {
                a
            },
{
    spelled!["open" "id" "reason"];
    a.lemma_reads();
    b.lemma_reads();
    let j = open_json(why, formal::Json::List(seq![a.formal(), b.formal()]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(!has_key(a.formal(), "open"@));
    assert(!has_key(b.formal(), "open"@));
    assert(form::word_of::<T>(a.formal()) == Some(a));
    assert(form::word_of::<T>(b.formal()) == Some(b));
}

/// The same of two names.
pub proof fn lemma_open_name(why: Unknown, a: Text, b: Text, c: means::Choice<Text>)
    requires
        form::name_option(
            open_json(why, formal::Json::List(seq![formal::Json::Str(a), formal::Json::Str(b)])),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                b
            } else {
                a
            },
{
    spelled!["open" "id" "reason"];
    let j = open_json(why, formal::Json::List(seq![formal::Json::Str(a), formal::Json::Str(b)]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
}

// ---- A test whose way with lists is open
/// Whether a value meets one of these.
pub open spec fn hits(w: World, p: means::Test, t: Value, values: Seq<Value>) -> bool {
    exists|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, t, values[j])
}

/// What a test holds for: the value as one, where the whole is compared, and
/// else one of its elements.
pub open spec fn held(w: World, p: means::Test, v: Value, values: Seq<Value>) -> bool {
    if taken(w.env, p.elements) is Whole {
        hits(w, p, one(v), values)
    } else {
        exists|i: int|
            0 <= i < listed(one(v)).len() && hits(w, p, #[trigger] listed(one(v))[i], values)
    }
}

/// Whether a test asks what most do, but for what it says of lists.
pub open spec fn usual_but_lists(p: means::Test) -> bool {
    &&& p.matches == means::Choice::Set(Quantor::Any)
    &&& p.negated == means::Choice::Set(false)
    &&& p.missing == means::Choice::Set(Truth::False)
    &&& p.both_missing == means::Choice::Set(Truth::False)
}

/// Values that are each no list of several stand for themselves.
proof fn lemma_ones(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !(one(#[trigger] values[i]) is List),
    ensures
        compared_with(values, Elements::Any) =~= values.map_values(|v: Value| one(v)),
    decreases values.len(),
{
    let each = |v: Value|
        match one(v) {
            Value::List(items) => if items.len() == 0 {
                seq![Value::Missing]
            } else {
                items
            },
            v => seq![v],
        };
    let ones = values.map_values(|v: Value| one(v));
    if values.len() > 0 {
        let rest = values.drop_first();
        lemma_ones(rest);
        assert(!(one(values[0]) is List));
        assert(values.map_values(each).drop_first() =~= rest.map_values(each));
        assert(values.map_values(each).first() == seq![one(values[0])]);
        assert(ones =~= seq![one(values[0])] + rest.map_values(|v: Value| one(v)));
    }
}

/// What a test says of values.
proof fn lemma_held(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual_but_lists(p),
        taken(w.env, p.elements) is Any || taken(w.env, p.elements) is Whole,
        taken(w.env, p.elements) is Any ==> forall|i: int|
            0 <= i < values.len() ==> !(one(#[trigger] values[i]) is List),
    ensures
        (opentide_semantics::test::test(w.env, w.module.tokenizers, p, v, values) is True) == held(
            w,
            p,
            v,
            values,
        ),
{
    hide(compare);
    reveal(opentide_semantics::test::test);
    let (e, own) = (w.env, w.module.tokenizers);
    let how = taken(e, p.elements);
    let t = one(v);
    lemma_one_is_settled(v);
    let against = compared_with(values, how);
    assert(against.len() == values.len() && forall|a: Value, j: int|
        0 <= j < values.len() ==> #[trigger] compare(e, own, p, a, against[j]) == compare(
            e,
            own,
            p,
            a,
            values[j],
        )) by {
        if how is Any {
            lemma_ones(values);
            assert forall|a: Value, j: int| 0 <= j < values.len() implies #[trigger] compare(
                e,
                own,
                p,
                a,
                against[j],
            ) == compare(e, own, p, a, values[j]) by {
                reveal(compare);
                lemma_one_is_settled(values[j]);
            }
        }
    }
    let said = |a: Value| any(against.map_values(|x: Value| compare(e, own, p, a, x)));
    assert forall|a: Value| (#[trigger] said(a)) is True == hits(w, p, a, values) by {
        let each = against.map_values(|x: Value| compare(e, own, p, a, x));
        if each.contains(Truth::True) {
            let j = choose|j: int| 0 <= j < each.len() && each[j] == Truth::True;
            assert(compare(e, own, p, a, against[j]) is True);
            assert(meets(w, p, a, values[j]));
        }
        if hits(w, p, a, values) {
            let j = choose|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, a, values[j]);
            assert(compare(e, own, p, a, against[j]) is True);
            assert(each[j] == Truth::True);
            assert(each.contains(each[j]));
        }
    }
    assert(!hits(w, p, Value::Missing, values)) by {
        reveal(compare);
    }
    let matching = |a: Value|
        {
            let each = against.map_values(|x: Value| compare(e, own, p, a, x));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert(matching =~= said);
    if t is Missing {
        assert(listed(t) =~= seq![t]);
    } else if let Value::List(items) = t {
        if how is Any && items.len() > 0 {
            let out = items.map_values(said);
            if out.contains(Truth::True) {
                let i = choose|i: int| 0 <= i < out.len() && out[i] == Truth::True;
                assert(said(items[i]) is True);
                assert(hits(w, p, listed(t)[i], values));
            }
            if held(w, p, v, values) {
                let i = choose|i: int|
                    0 <= i < listed(t).len() && hits(w, p, #[trigger] listed(t)[i], values);
                assert(said(items[i]) is True);
                assert(out[i] == Truth::True);
                assert(out.contains(out[i]));
            }
        } else if how is Whole {
            assert(said(t) is True == hits(w, p, t, values));
        }
    } else {
        assert(listed(t) =~= seq![t]);
        assert(said(t) is True == hits(w, p, t, values));
        assert(how is Any ==> held(w, p, v, values) == hits(w, p, listed(t)[0], values));
    }
}

/// A test holds for what [`held`] says.
pub proof fn lemma_held_tells(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        usual_but_lists(p),
        taken(w.env, p.elements) is Any || taken(w.env, p.elements) is Whole,
        taken(w.env, p.elements) is Any ==> forall|i: int|
            0 <= i < values.len() ==> !(one(#[trigger] values[i]) is List),
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]),
    ensures
        tells(w, means::Predicate::Test(p), at, held(w, p, v, values)),
{
    reveal(tells);
    reveal(gives);
    let holds = held(w, p, v, values);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, p.values[i], at, values[i]));
        }
        if let Ok(of) = each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
            lemma_held(w, p, v, values);
        }
    }
}

// ---- A parameter
/// A parameter has the value that it is given there.
pub proof fn lemma_param_gives(w: World, name: Text, at: Scope, v: Value)
    requires
        at.params.contains_pair(name, v),
    ensures
        gives(w, means::Term::Param(name), at, v),
{
    reveal(gives);
    broadcast use lemma_param;

}

// ---- Every match of a pattern of RE2
/// The function that gives every match of a pattern of RE2.
pub open spec fn every_re2(pattern: Text) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Re2),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: None,
        no_match: means::Choice::Set(opentide_semantics::words::NoMatch::Missing),
        all: means::Choice::Set(true),
        max: None,
    }
}

/// Whether a value writes that call.
pub open spec fn writes_every_re2(j: formal::Json, pattern: Text) -> bool {
    &&& canonical_get(j, "call"@) == Some(formal::Json::Str("capture"@))
    &&& canonical_get(j, "pattern"@) == Some(formal::Json::Str(pattern))
    &&& canonical_get(j, "dialect"@) == Some(formal::Json::Str("re2"@))
    &&& canonical_get(j, "case"@) == Some(formal::Json::Str("exact"@))
    &&& canonical_get(j, "all"@) == Some(formal::Json::Bool(true))
    &&& canonical_get(j, "flags"@) is None
    &&& canonical_get(j, "group"@) is None
    &&& canonical_get(j, "no_match"@) is None
    &&& canonical_get(j, "max"@) is None
}

/// It is read as it.
pub proof fn lemma_every_re2(j: formal::Json, pattern: Text, f: means::Function)
    requires
        writes_every_re2(j, pattern),
        says_function(j, f),
    ensures
        f == every_re2(pattern),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "all" "flags" "group" "no_match" "max" "re2" "exact"];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Re2.lemma_reads();
    Case::Exact.lemma_reads();
    opentide_semantics::alike::lemma_word(true, formal::Json::Bool(true));
}

/// The matches of a pattern of RE2 in a text.
pub open spec fn re2_matches(pattern: Text, s: Text) -> Seq<Value> {
    match regex_matches(Dialect::Re2, pattern, Seq::empty(), Case::Exact, Asks::Groups, s) {
        Some(found) => captured(found, CaptureGroup::Number(0)),
        None => Seq::empty(),
    }
}

/// Those of one value: of its text, and none where it has none.
pub open spec fn own_re2(pattern: Text, v: Value) -> Value {
    match as_text(v) {
        Some(s) => if re2_matches(pattern, s).len() > 0 {
            Value::List(re2_matches(pattern, s))
        } else {
            Value::Missing
        },
        None => Value::Missing,
    }
}

/// Those of each element of a value, in one list.
pub open spec fn all_re2(pattern: Text, v: Value) -> Value {
    match one(v) {
        Value::List(items) => Value::List(
            present(items.map_values(|v: Value| listed(own_re2(pattern, v))).flatten()),
        ),
        v => own_re2(pattern, v),
    }
}

/// Whether a match in a text is so.
pub open spec fn some_re2(pattern: Text, s: Text, is: spec_fn(Text) -> bool) -> bool {
    exists|k: int|
        0 <= k < re2_matches(pattern, s).len() && is((#[trigger] re2_matches(pattern, s)[k])->Str_0)
}

/// Every match is a text.
pub proof fn lemma_re2_texts(pattern: Text, s: Text)
    ensures
        forall|i: int|
            0 <= i < re2_matches(pattern, s).len() ==> (#[trigger] re2_matches(
                pattern,
                s,
            )[i]) is Str,
{
    if let Some(found) = regex_matches(
        Dialect::Re2,
        pattern,
        Seq::empty(),
        Case::Exact,
        Asks::Groups,
        s,
    ) {
        lemma_groups_texts(found);
    }
}

proof fn lemma_groups_texts(found: Seq<Match>)
    ensures
        forall|i: int|
            0 <= i < captured(found, CaptureGroup::Number(0)).len() ==> (#[trigger] captured(
                found,
                CaptureGroup::Number(0),
            )[i]) is Str,
    decreases found.len(),
{
    if found.len() > 0 {
        lemma_groups_texts(found.drop_last());
    }
}

/// What the function gives for one value.
proof fn lemma_function_re2(
    e: Env,
    pattern: Text,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 1,
        one(of[0]) == of[0],
        !(of[0] is Missing) && !(of[0] is List),
    ensures
        function(e, every_re2(pattern), of, inner) == Ok::<Value, Stop>(own_re2(pattern, of[0])),
{
    reveal(function);
}

/// What the call gives for a value that is no list of several.
pub proof fn lemma_one_re2(e: Env, pattern: Text, v: Value, given: Seq<Value>)
    requires
        given == seq![v],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, every_re2(pattern), given, false, inner) == Ok::<Value, Stop>(
                own_re2(pattern, v),
            ),
{
    reveal(call);
    lemma_one_is_settled(v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, every_re2(pattern), given, false, inner) == Ok::<Value, Stop>(
            own_re2(pattern, v),
        ) by {
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        assert(args[0] == one(v));
        assert(as_text(one(v)) == as_text(v));
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
        } else {
            lemma_function_re2(e, pattern, args, inner);
        }
    }
}

/// And for each element of one.
pub proof fn lemma_each_re2(e: Env, pattern: Text, v: Value, given: Seq<Value>)
    requires
        given == seq![v],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, every_re2(pattern), given, true, inner) == Ok::<Value, Stop>(
                all_re2(pattern, v),
            ),
{
    reveal(call);
    lemma_one_is_settled(v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, every_re2(pattern), given, true, inner) == Ok::<Value, Stop>(
            all_re2(pattern, v),
        ) by {
        let f = every_re2(pattern);
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        assert(args[0] == one(v));
        assert(as_text(one(v)) == as_text(v));
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
            assert(!some_list(args, 1));
            assert(!some_missing(args));
            let items = one(v)->List_0;
            let g = |i: int|
                if one(items[i]) is Missing || one(items[i]) is List {
                    Ok(Value::Missing)
                } else {
                    function(e, f, args.update(0, one(items[i])), inner)
                };
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
                own_re2(pattern, items[i]),
            ) by {
                lemma_one_is_settled(items[i]);
                assert(as_text(one(items[i])) == as_text(items[i]));
                if !(one(items[i]) is Missing || one(items[i]) is List) {
                    lemma_function_re2(e, pattern, args.update(0, one(items[i])), inner);
                }
            }
            lemma_each(items.len(), g);
            if let Ok(found) = each(items.len(), g) {
                assert forall|i: int| 0 <= i < items.len() implies #[trigger] found[i] == own_re2(
                    pattern,
                    items[i],
                ) by {
                    assert(g(i) == Ok::<Value, Stop>(found[i]));
                }
                assert(found.map_values(|v: Value| listed(v)) =~= items.map_values(
                    |v: Value| listed(own_re2(pattern, v)),
                ));
            }
        } else {
            lemma_function_re2(e, pattern, args, inner);
        }
    }
}

/// A match of one value is so.
proof fn lemma_own_re2(pattern: Text, v: Value, is: spec_fn(Text) -> bool, j: int)
    requires
        0 <= j < listed(own_re2(pattern, v)).len(),
        as_text(listed(own_re2(pattern, v))[j]) matches Some(s) && is(s),
    ensures
        as_text(v) matches Some(s) && some_re2(pattern, s, is),
{
    if let Some(s) = as_text(v) {
        lemma_re2_texts(pattern, s);
        if re2_matches(pattern, s).len() > 0 {
            assert(is(re2_matches(pattern, s)[j]->Str_0));
        }
    }
}

/// A match of a value is so when one in a text of it is.
pub proof fn lemma_some_re2(pattern: Text, v: Value, is: spec_fn(Text) -> bool)
    ensures
        has_text(all_re2(pattern, v), is) == has_text(v, |s: Text| some_re2(pattern, s, is)),
{
    let so = |x: Value| as_text(x) matches Some(s) && is(s);
    let inner = |s: Text| some_re2(pattern, s, is);
    let all = all_re2(pattern, v);
    lemma_one_is_settled(v);
    if let Value::List(items) = one(v) {
        let lists = items.map_values(|v: Value| listed(own_re2(pattern, v)));
        let flat = lists.flatten();
        lemma_flattened(lists, so);
        lemma_present_has(flat, so);
        let list = |x: Value| x is List;
        assert forall|i: int, j: int| 0 <= i < lists.len() && 0 <= j < lists[i].len() implies !list(
            #[trigger] lists[i][j],
        ) by {
            if let Some(s) = as_text(items[i]) {
                lemma_re2_texts(pattern, s);
            }
        }
        lemma_flattened(lists, list);
        lemma_present_has(flat, list);
        let left = present(flat);
        assert forall|i: int| 0 <= i < left.len() implies !((#[trigger] left[i]) is List) by {
            assert(!list(left[i]));
        }
        lemma_flat(left);
        assert(has_text(all, is) == exists|i: int| 0 <= i < left.len() && so(#[trigger] left[i]))
            by {
            if has_text(all, is) {
                let i = choose|i: int|
                    0 <= i < listed(one(all)).len() && (as_text(
                        #[trigger] listed(one(all))[i],
                    ) matches Some(s) && is(s));
                assert(so(left[i]));
            }
            if exists|i: int| 0 <= i < left.len() && so(#[trigger] left[i]) {
                let i = choose|i: int| 0 <= i < left.len() && so(#[trigger] left[i]);
                assert(as_text(listed(one(all))[i]) matches Some(s) && is(s));
            }
        }
        if exists|i: int, j: int|
            0 <= i < lists.len() && 0 <= j < lists[i].len() && so(#[trigger] lists[i][j]) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < lists.len() && 0 <= j < lists[i].len() && so(#[trigger] lists[i][j]);
            lemma_own_re2(pattern, items[i], is, j);
            assert(inner(as_text(items[i])->0));
        }
        if has_text(v, inner) {
            let i = choose|i: int|
                0 <= i < items.len() && (as_text(#[trigger] items[i]) matches Some(s) && inner(s));
            let s = as_text(items[i])->0;
            let k = choose|k: int|
                0 <= k < re2_matches(pattern, s).len() && is(
                    (#[trigger] re2_matches(pattern, s)[k])->Str_0,
                );
            lemma_re2_texts(pattern, s);
            assert(so(lists[i][k]));
        }
    } else {
        let own = one(v);
        assert(as_text(own) == as_text(v));
        assert(listed(one(v)) == seq![own]);
        assert(all == own_re2(pattern, own));
        if let Value::List(found) = all {
            let s = as_text(own)->0;
            lemma_re2_texts(pattern, s);
            lemma_flat(found);
            if exists|i: int| 0 <= i < found.len() && so(#[trigger] found[i]) {
                let i = choose|i: int| 0 <= i < found.len() && so(#[trigger] found[i]);
                assert(is(re2_matches(pattern, s)[i]->Str_0));
                assert(inner(s));
                assert(as_text(listed(one(v))[0]) == Some(s));
            }
            if inner(s) {
                let k = choose|k: int|
                    0 <= k < re2_matches(pattern, s).len() && is(
                        (#[trigger] re2_matches(pattern, s)[k])->Str_0,
                    );
                assert(so(found[k]));
            }
        } else {
            assert(listed(one(all))[0] is Missing);
        }
    }
}

// ---- The words of a row as one text
/// The text of each of some values.
pub open spec fn texts_of(of: Seq<Value>) -> Seq<Text> {
    of.map_values(|v: Value| as_text(v)->0)
}

/// Every value of a row has a text.
pub proof fn lemma_leaves_have_text(v: Value)
    ensures
        forall|i: int| 0 <= i < leaves(v).len() ==> (as_text(#[trigger] leaves(v)[i])) is Some,
    decreases v,
{
    let none = |x: Value| as_text(x) is None;
    match v {
        Value::List(items) => {
            let all = leaves_of(items);
            assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all[i].len() implies !none(
                #[trigger] all[i][j],
            ) by {
                lemma_leaves_have_text(items[i]);
                assert(as_text(leaves(items[i])[j]) is Some);
            }
            lemma_flattened(all, none);
            assert forall|i: int| 0 <= i < leaves(v).len() implies (as_text(
                #[trigger] leaves(v)[i],
            )) is Some by {
                assert(!none(all.flatten()[i]));
            }
        },
        Value::Map(items) => {
            let all = leaves_under(items);
            assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all[i].len() implies !none(
                #[trigger] all[i][j],
            ) by {
                lemma_leaves_have_text(items[i].1);
                assert(as_text(leaves(items[i].1)[j]) is Some);
            }
            lemma_flattened(all, none);
            assert forall|i: int| 0 <= i < leaves(v).len() implies (as_text(
                #[trigger] leaves(v)[i],
            )) is Some by {
                assert(!none(all.flatten()[i]));
            }
        },
        _ => {},
    }
}

proof fn lemma_texts_of(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (as_text(#[trigger] of[i])) is Some,
    ensures
        all_texts(of) == Some(texts_of(of)),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(texts_of(of) =~= Seq::empty());
    } else {
        lemma_texts_of(of.drop_last());
        assert(as_text(of.last()) is Some);
        assert(texts_of(of) =~= texts_of(of.drop_last()).push(as_text(of.last())->0));
    }
}

/// What `join` gives for values that each have a text.
#[verifier::spinoff_prover]
pub proof fn lemma_join_texts(e: Env, of: Seq<Value>, by: Text, args: Seq<Value>)
    requires
        args == seq![Value::List(of), Value::Str(by)],
        forall|i: int| 0 <= i < of.len() ==> (as_text(#[trigger] of[i])) is Some,
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, means::Function::Join, args, false, inner) == Ok::<Value, Stop>(
                Value::Str(joined(texts_of(of), by)),
            ),
{
    reveal(call);
    reveal(function);
    lemma_texts_of(of);
    assert(args[0] == Value::List(of) && args[1] == Value::Str(by));
    assert(!some_missing(args));
}

} // verus!

verus! {

// ---- Any value
/// A term that names no candidates has the value the environment has for it.
pub proof fn lemma_any_value(w: World, open: means::Open<means::Term>, at: Scope)
    requires
        open.candidates is None,
    ensures
        gives(w, means::Term::Open(open), at, (w.env.opened)(open.id).value),
{
    reveal(gives);
    broadcast use lemma_open_term;

}

} // verus!
