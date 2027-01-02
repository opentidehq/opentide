//! What is claimed of the terms that [`mixed`](super::mixed) makes `sort`'s keys of.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::compared::{lemma_asked, tested_as};
#[cfg(verus_keep_ghost)]
use super::compared::{lemma_passes_one, one_holds, plainly as plainly_how};
#[cfg(verus_keep_ghost)]
use super::expression::captured::{had, lemma_all_present};
#[cfg(verus_keep_ghost)]
use super::expression::finds::{is_found, one_found};
#[cfg(verus_keep_ghost)]
use super::expression::{asks, base_test};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::lists::finds;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{found, octets, whole};
#[cfg(verus_keep_ghost)]
use super::mixed::ADDRESS;
#[cfg(verus_keep_ghost)]
use super::patterned::walk;
#[cfg(verus_keep_ghost)]
use super::patterned_finds::{lemma_caught, lemma_finds, matches_of};
#[cfg(verus_keep_ghost)]
use super::text_kinds::{address_key, whole_key};
#[cfg(verus_keep_ghost)]
use super::text_patterns::{lemma_address_leads, lemma_address_walks, lemma_address_written};
#[cfg(verus_keep_ghost)]
use super::text_shapes::{address_pat, in_double};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_has_text, lemma_one_again, made_call};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Op;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::{cases_say, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, lemma_test_cased};
#[cfg(verus_keep_ghost)]
use crate::made::{put_in, put_later};
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::tested::{lemma_made_so_tells, made_so};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::tells;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Kind;
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, numbered_group, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::nearest;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::fresh;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, is_number, leading, read_number, split, starts, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{key, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

verus! {

/// What a group of a pattern's first match holds in a text: nothing of what is no text.
pub(in crate::spl) open spec fn part_value(p: Text, group: nat, v: Value) -> Value {
    match v {
        Value::Str(t) => match found(p, Asks::First, t) {
            Some(ms) => if ms.len() > 0 {
                match numbered_group(ms[0], group) {
                    Some(s) => Value::Str(s),
                    None => Value::Missing,
                }
            } else {
                Value::Missing
            },
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// `capture` of a group by its number, as the module says it.
pub(in crate::spl) open spec fn part_call(p: Text, group: nat) -> means::Function {
    means::Function::Capture {
        pattern: p,
        dialect: means::Choice::Set(Dialect::Pcre),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// It is read as that.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_part_read(j: formal::Json, p: Text, group: u32)
    requires
        get(j, "call"@) == Some(formal::Json::Str("capture"@)),
        get(j, "pattern"@) == Some(formal::Json::Str(p)),
        get(j, "dialect"@) == Some(Dialect::Pcre.formal()),
        get(j, "case"@) == Some(Case::Exact.formal()),
        get(j, "group"@) == Some(formal::Json::Int(group as int)),
        get(j, "all"@) is None,
        get(j, "flags"@) is None,
        get(j, "no_match"@) is None,
        get(j, "max"@) is None,
    ensures
        super::expression::texted::reads_as(j, part_call(p, group as nat)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture"];
    Dialect::Pcre.lemma_reads();
    Case::Exact.lemma_reads();
    reveal(form::function_form);
    reveal(form::capture_form);
}

/// What the call gives of one value that is a text or nothing.
#[verifier::spinoff_prover]
proof fn lemma_part_called(
    e: Env,
    p: Text,
    group: nat,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Str || v is Missing,
    ensures
        call(e, part_call(p, group), seq![v], false, inner) == Ok::<Value, Stop>(
            part_value(p, group, v),
        ),
{
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(one(v) == v);
    assert(own =~= seq![v]);
    assert(own[0] == v);
    if v is Missing {
        assert(some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        lemma_has_text(v);
        reveal(function);
    }
}

/// So a term that reads as that call is worth it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_part_gives(
    w: opentide_semantics::meaning::World,
    at: Scope,
    x: means::Term,
    p: Text,
    group: nat,
    v: Value,
)
    requires
        v is Str || v is Missing,
        x matches means::Term::Call(g, xs, to) && g == part_call(p, group) && !to && xs.len() == 1
            && crate::told::gives(w, xs[0], at, v),
    ensures
        crate::told::gives(w, x, at, part_value(p, group, v)),
{
    let u = part_value(p, group, v);
    let f = part_call(p, group);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(u) by {
        lemma_part_called(w.env, p, group, v, inner);
    }
    lemma_call_gives(w, f, x->Call_1, false, at, seq![v], u);
}

// ---- What the keys are asked of
/// Whether a value is nothing, or a text whose numbers a double holds.
pub(in crate::spl) open spec fn sortable(v: Value) -> bool {
    v is Missing || (v matches Value::Str(t) && in_double(t))
}

/// What a whole number is as a double.
pub(in crate::spl) open spec fn double_of(n: nat) -> Value {
    Value::Real(nearest(n as int, 1)->0)
}

/// What [`mixed::address`](super::mixed) is worth: the four numbers of an address.
pub(in crate::spl) open spec fn address_worth(v: Value) -> Value {
    match v {
        Value::Str(t) => match octets(t) {
            Some(four) => Value::List(four.map_values(|n: nat| double_of(n))),
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// The pattern of an address is found exactly in one.
pub(in crate::spl) proof fn lemma_address_found(t: Text)
    ensures
        finds(ADDRESS@, t) <==> octets(t) is Some,
{
    lemma_address_written();
    lemma_finds(address_pat(), t, Asks::Part);
    lemma_address_leads(t);
}

/// Each group of it holds its number.
pub(in crate::spl) proof fn lemma_address_part(t: Text, group: nat)
    requires
        octets(t) is Some,
        1 <= group <= 4,
    ensures
        octets(t)->0.len() == 4,
        part_value(ADDRESS@, group, Value::Str(t)) matches Value::Str(d) && whole(d) == Some(
            octets(t)->0[group - 1],
        ),
{
    lemma_address_written();
    lemma_address_walks(t);
    lemma_caught(address_pat(), t);
    let end = walk(address_pat(), 0, t, fresh(0, 4))->0;
    let ms = matches_of(address_pat(), Asks::First, t)->0;
    let k = group - 1;
    assert(end.groups[k] is Some);
    assert(ms[0].groups[k + 1] == ms[0].groups[group as int]);
}

/// Digits cast to `real` are their number.
pub(in crate::spl) proof fn lemma_digits_cast(d: Text, n: nat)
    requires
        whole(d) == Some(n),
        n < 0x10_0000_0000_0000,
    ensures
        as_kind(Value::Str(d), Kind::Real, None) == double_of(n),
        key(double_of(n)) == whole_key(n as int),
{
    assert(leading(d) > 0);
    assert(unsigned(d) == d);
    assert(d.skip(d.len() as int) =~= Seq::<char>::empty());
    assert(is_number(d));
    assert(read_number(d) == Some(Value::Int(n as int)));
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    crate::told::doubles::lemma_whole_double(n, 1);
    assert(n * 1 == n);
    lemma_one_again(Value::Str(d));
}

/// So it has the third key.
pub(in crate::spl) proof fn lemma_address_keyed(t: Text)
    requires
        in_double(t),
    ensures
        key(address_worth(Value::Str(t))) == address_key(t),
{
    if let Some(four) = octets(t) {
        let made = four.map_values(|n: nat| double_of(n));
        assert(four.len() == 4);
        assert forall|i: int| 0 <= i < 4 implies key(#[trigger] made[i]) == whole_key(
            four[i] as int,
        ) by {
            assert(four[i] < 0x10_0000_0000_0000);
            assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
            crate::told::doubles::lemma_whole_double(four[i], 1);
            assert(four[i] * 1 == four[i]);
        }
        let want = four.map_values(|n: nat| whole_key(n as int));
        assert(key(Value::List(made))->List_0 =~= want);
    }
}

/// A pattern is found in one text where it is found in it.
pub(in crate::spl) proof fn lemma_one_text_found(t: Text, p: Text)
    ensures
        one_found(Value::Str(t), p) <==> finds(p, t),
{
    let all = listed(one(Value::Str(t)));
    assert(one(Value::Str(t)) == Value::Str(t));
    assert(all =~= seq![Value::Str(t)]);
    assert(as_text(Value::Str(t)) == Some(t));
    if finds(p, t) {
        assert(is_found(all[0], p));
    }
}

// ---- The witnesses
/// Where a character first stands in a text, from a place on.
pub(in crate::spl) proof fn lemma_find_char(s: Text, c: char, from: nat)
    requires
        from <= s.len(),
    ensures
        match find(s, seq![c], from) {
            Some(k) => from <= k < s.len() && s[k as int] == c && forall|i: int|
                from <= i < k ==> #[trigger] s[i] != c,
            None => forall|i: int| from <= i < s.len() ==> #[trigger] s[i] != c,
        },
    decreases s.len() - from,
{
    let one_of = seq![c];
    if from < s.len() {
        assert(starts(s.skip(from as int), one_of) <==> s[from as int] == c) by {
            assert(s.skip(from as int).take(1) =~= seq![s[from as int]]);
            assert(seq![s[from as int]][0] == s[from as int]);
        }
        if s[from as int] != c {
            lemma_find_char(s, c, from + 1);
        }
    } else {
        assert(s.skip(from as int).len() == 0);
        assert(find(s, one_of, from + 1) is None);
    }
}

/// `10.2.0.1` is an address, so its third key is a list. That no `HUGE` and no `LONG_HEX` is
/// found in it, which [`sortable`] also asks, is not witnessed: no lemma reads those patterns.
proof fn check_address()
    ensures
        octets("10.2.0.1"@) is Some,
        address_worth(Value::Str("10.2.0.1"@)) is List,
{
    reveal_strlit("10.2.0.1");
    reveal_strlit(".");
    let t = "10.2.0.1"@;
    let dot = "."@;
    assert(dot =~= seq!['.']);
    assert(t =~= seq!['1', '0', '.', '2', '.', '0', '.', '1']);
    let (a, b, c, d) = (seq!['1', '0'], seq!['2'], seq!['0'], seq!['1']);
    let (u, v, x) = (seq!['2', '.', '0', '.', '1'], seq!['0', '.', '1'], d);
    assert(split(x, dot) =~= seq![d]) by {
        lemma_find_char(x, '.', 0);
        assert(x[0] == '1');
    }
    assert(split(v, dot) =~= seq![c, d]) by {
        lemma_find_char(v, '.', 0);
        assert(v[0] == '0' && v[1] == '.');
        assert(v.take(1) =~= c);
        assert(v.skip(2) =~= x);
    }
    assert(split(u, dot) =~= seq![b, c, d]) by {
        lemma_find_char(u, '.', 0);
        assert(u[0] == '2' && u[1] == '.');
        assert(u.take(1) =~= b);
        assert(u.skip(2) =~= v);
    }
    assert(split(t, dot) =~= seq![a, b, c, d]) by {
        lemma_find_char(t, '.', 0);
        assert(t[0] == '1' && t[1] == '0' && t[2] == '.');
        assert(t.take(2) =~= a);
        assert(t.skip(3) =~= u);
    }
    assert(whole(a) is Some && whole(b) is Some && whole(c) is Some && whole(d) is Some) by {
        reveal_with_fuel(leading, 3);
        assert(a.skip(1) =~= seq!['0']);
    }
}

// ---- The terms
/// A list of four numbers is that list.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_list_called(
    e: Env,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Real || values[i] is Int,
    ensures
        call(e, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
            Value::List(values),
        ),
{
    reveal(call);
    reveal(function);
    let own = values.map_values(|v: Value| one(v));
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] own[i] == values[i] by {
        assert(values[i] is Real || values[i] is Int);
    }
    assert(own =~= values);
    lemma_all_present(values);
}

/// `choose` is worth what its first case that holds has, or what stands after the cases.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_chosen(
    w: World,
    at: Scope,
    r: Term,
    cases: Seq<(Predicate, Term)>,
    other: Option<Term>,
    k: int,
    holds: Seq<bool>,
    v: Value,
)
    requires
        holds.len() == cases.len(),
        forall|i: int| 0 <= i < cases.len() ==> true_when(w, (#[trigger] cases[i]).0, at, holds[i]),
        0 <= k <= cases.len(),
        forall|i: int| 0 <= i < k ==> !holds[i],
        k < cases.len() ==> holds[k] && worth(w, cases[k].1, at, v),
        k == cases.len() ==> had(w, other, at, v),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && match (other, o) {
                (Some(of), Some(y)) => says_term(of.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let ps = x->Choose_0;
        let o = x->Choose_1;
        assert(cases_say(cases, ps));
        assert forall|i: int| 0 <= i < ps.len() implies tells(
            w,
            #[trigger] ps[i].0,
            at,
            holds[i],
        ) by {
            assert(says(cases[i].0.formal(), ps[i].0));
        }
        if k < cases.len() {
            assert(says_term(cases[k].1.formal(), ps[k].1));
        }
        lemma_choose_gives(w, ps, o, at, k, holds, v);
    }
}

/// `address` is worth the four numbers, from what its terms are.
#[verifier::spinoff_prover]
proof fn lemma_address_chosen(
    w: World,
    at: Scope,
    given: Seq<Term>,
    listed: Term,
    test: Predicate,
    cases: Seq<(Predicate, Term)>,
    r: Term,
    v: Value,
)
    requires
        sortable(v),
        given.len() == 4,
        forall|i: int|
            0 <= i < 4 ==> worth(
                w,
                #[trigger] given[i],
                at,
                as_kind(part_value(ADDRESS@, (i + 1) as nat, v), Kind::Real, None),
            ),
        true_when(w, test, at, one_found(v, ADDRESS@)),
        cases == seq![(test, listed)],
        made_call(listed, means::Function::List, given),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && o is None),
    ensures
        worth(w, r, at, address_worth(v)),
{
    let yes = one_found(v, ADDRESS@);
    match v {
        Value::Str(t) => {
            lemma_one_text_found(t, ADDRESS@);
            lemma_address_found(t);
            if octets(t) is Some {
                lemma_address_listed(w, at, given, listed, t);
            }
        },
        _ => {
            assert(!yes);
        },
    }
    assert(cases[0] == (test, listed));
    lemma_chosen(
        w,
        at,
        r,
        cases,
        None,
        if yes {
            0
        } else {
            1
        },
        seq![yes],
        address_worth(v),
    );
}

/// The list of them is that of the four numbers.
#[verifier::spinoff_prover]
proof fn lemma_address_listed(w: World, at: Scope, given: Seq<Term>, listed: Term, t: Text)
    requires
        in_double(t),
        octets(t) is Some,
        given.len() == 4,
        forall|i: int|
            0 <= i < 4 ==> worth(
                w,
                #[trigger] given[i],
                at,
                as_kind(part_value(ADDRESS@, (i + 1) as nat, Value::Str(t)), Kind::Real, None),
            ),
        made_call(listed, means::Function::List, given),
    ensures
        worth(w, listed, at, address_worth(Value::Str(t))),
{
    let four = octets(t)->0;
    lemma_address_part(t, 1);
    let values = four.map_values(|n: nat| double_of(n));
    assert forall|i: int| 0 <= i < 4 implies worth(w, #[trigger] given[i], at, values[i]) by {
        lemma_address_part(t, (i + 1) as nat);
        let d = part_value(ADDRESS@, (i + 1) as nat, Value::Str(t))->Str_0;
        assert(four[i] < 0x10_0000_0000_0000);
        lemma_digits_cast(d, four[i]);
    }
    assert(comes_out(w.env, means::Function::List, values, Value::List(values))) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
                Value::List(values),
            ) by {
            lemma_list_called(w.env, values, inner);
        }
    }
    lemma_call_worth(w, listed, means::Function::List, given, at, values, Value::List(values));
}

/// So `address` is worth the four numbers, from what each of its terms is made to be.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_address(
    of: Term,
    parts: Seq<Term>,
    given: Seq<Term>,
    own: Term,
    listed: Term,
    test: Predicate,
    cases: Seq<(Predicate, Term)>,
    r: Term,
)
    requires
        parts.len() == 4,
        given.len() == 4,
        forall|i: int, w: World, at: Scope, v: Value|
            0 <= i < 4 && #[trigger] worth(w, of, at, v) && (v is Str || v is Missing) ==> worth(
                w,
                #[trigger] parts[i],
                at,
                part_value(ADDRESS@, (i + 1) as nat, v),
            ),
        forall|i: int, w: World, at: Scope, v: Value|
            0 <= i < 4 && #[trigger] worth(w, parts[i], at, v) ==> worth(
                w,
                #[trigger] given[i],
                at,
                as_kind(v, Kind::Real, None),
            ),
        own.formal() == of.formal(),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, own, at, v) ==> true_when(w, test, at, one_found(v, ADDRESS@)),
        cases == seq![(test, listed)],
        made_call(listed, means::Function::List, given),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && o is None),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) && sortable(v) ==> worth(w, r, at, address_worth(v)),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) && sortable(v) implies worth(w, r, at, address_worth(v)) by {
        assert(worth(w, own, at, v));
        assert(v is Str || v is Missing);
        assert forall|i: int| 0 <= i < 4 implies worth(
            w,
            #[trigger] given[i],
            at,
            as_kind(part_value(ADDRESS@, (i + 1) as nat, v), Kind::Real, None),
        ) by {
            assert(worth(w, parts[i], at, part_value(ADDRESS@, (i + 1) as nat, v)));
        }
        lemma_address_chosen(w, at, given, listed, test, cases, r, v);
    }
}

// ---- The tests of texts
/// `is` of two texts with `case` exact holds where they are the same.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_equal_text(
    w: World,
    at: Scope,
    before: Predicate,
    r: Predicate,
    of: Term,
    given: Term,
    s: Text,
    t: Text,
)
    requires
        asks(before.formal(), of.formal(), Op::Eq(None), given.formal()),
        put_in(before.formal(), "case"@, Case::Exact.formal(), r.formal()),
        worth(w, of, at, Value::Str(s)),
        worth(w, given, at, Value::Str(t)),
    ensures
        true_when(w, r, at, s == t),
{
    lemma_asked(before.formal(), of.formal(), Op::Eq(None), given.formal());
    let (u, b) = (Value::Str(s), Value::Str(t));
    lemma_cased_test(w, at, before.formal(), r, of, Op::Eq(None), given, means::Op::Eq, u, b);
    assert(one(u) == u);
    let all = listed(u);
    assert(all =~= seq![u]);
    let asked = asking(means::Op::Eq, Case::Exact, None);
    lemma_same_text(w.env, w.module.tokenizers, s, t);
    assert((compare(w.env, w.module.tokenizers, asked, all[0], b) is True) == (s == t));
}

/// A test that `is` made, with `case` exact put in it, holds when a value of the tested meets the
/// given one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_cased_test(
    w: World,
    at: Scope,
    before: formal::Json,
    r: Predicate,
    of: Term,
    op: Op,
    given: Term,
    means_op: means::Op,
    u: Value,
    b: Value,
)
    requires
        op == Op::Eq(None) || op == Op::Lt,
        op == Op::Eq(None) ==> means_op == means::Op::Eq,
        op == Op::Lt ==> means_op == means::Op::Lt,
        tested_as(before, base_test(of.formal(), op, given.formal()), None, false),
        put_in(before, "case"@, Case::Exact.formal(), r.formal()),
        worth(w, of, at, u),
        worth(w, given, at, b),
        !(b is List),
        !(b is Missing),
    ensures
        true_when(
            w,
            r,
            at,
            exists|i: int|
                0 <= i < listed(one(u)).len() && compare(
                    w.env,
                    w.module.tokenizers,
                    asking(means_op, Case::Exact, None),
                    #[trigger] listed(one(u))[i],
                    b,
                ) is True,
        ),
{
    letters!["case" "match" "as" "elements" "negated" "both_missing" "test" "op" "values" "missing"];
    let base = base_test(of.formal(), op, given.formal());
    let values = super::expression::one_value(given.formal());
    let how = plainly_how(None, false);
    let holds = one_holds(w.env, w.module.tokenizers, means_op, Case::Exact, None, false, u, b);
    assert(compares(base, of.formal(), op, values, Truth::False.formal())) by {
        assert(op.says() =~= Seq::<(Seq<char>, formal::Json)>::empty());
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        assert forall|k: Seq<char>| !put_later(k) && k != "case"@ implies #[trigger] get(
            r.formal(),
            k,
        ) == get(base, k) by {
            assert(get(before, k) == get(base, k));
        }
        assert(get(r.formal(), "match"@) == get(before, "match"@));
        assert(get(r.formal(), "as"@) == get(before, "as"@));
        assert(get(r.formal(), "elements"@) == get(before, "elements"@));
        assert(get(r.formal(), "negated"@) == get(before, "negated"@));
        assert(get(r.formal(), "both_missing"@) == get(before, "both_missing"@));
        lemma_test_cased(
            base,
            r.formal(),
            of.formal(),
            op,
            values,
            Truth::False.formal(),
            Case::Exact.formal(),
            p,
        );
        Truth::False.lemma_reads();
        Case::Exact.lemma_reads();
        let t = p->Test_0;
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(made_so(p, of, op, seq![given], how));
        lemma_made_so_tells(w, p, of, op, seq![given], how, at, u, seq![b]);
        lemma_passes_one(w.env, w.module.tokenizers, means_op, Case::Exact, None, false, u, b);
    }
}

proof fn lemma_same_text(e: Env, own: Map<Text, Text>, s: Text, t: Text)
    ensures
        (compare(
            e,
            own,
            asking(means::Op::Eq, Case::Exact, None),
            Value::Str(s),
            Value::Str(t),
        ) is True) == (s == t),
{
    assert(one(Value::Str(s)) == Value::Str(s));
    assert(one(Value::Str(t)) == Value::Str(t));
}

} // verus!
