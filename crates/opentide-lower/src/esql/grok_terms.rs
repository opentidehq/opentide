//! What the groups of a `GROK` pattern take of a value, as terms.
//!
//! Verus: proved in #5242
//!
//! A pattern is matched against each text of a value, and a group has what the first match
//! holds in it. A group with a type is made a number. Where one text of a group is no number of
//! its type, no column of the pattern has a value: measured on Elasticsearch 9.5.6, for a list
//! too. [`held`] says so, and [`column`] is proved to have it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, group_of, group_text, present, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, over_elements, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, CaptureGroup};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, contains, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic_proof::lemma_choose_else_one;
#[cfg(verus_keep_ghost)]
use super::call_proof::lemma_plain_box;
use super::dates::of_an_integer;
#[cfg(verus_keep_ghost)]
use super::dates_proof::cut_to;
use super::expr::pure;
use super::grokked::{Group, Number, ReadGrok};
#[cfg(verus_keep_ghost)]
use super::grokked::{Named, Reading, groups_say};
#[cfg(verus_keep_ghost)]
use super::meaning::narrow;
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_choose_one;
#[cfg(verus_keep_ghost)]
use super::value::Ty;
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_mapped_worth, lemma_one_again,
    made_call, over_each,
};
use crate::cast::{number, whole_number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, cases_say, compares, each, lemma_usual, plainly, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, asks, lemma_any_tells, lemma_asks_worth, lemma_constant_worth, lemma_not_tells,
    lemma_plain_gives, lemma_present_tells, lemma_some_tells, lemma_tests_tell, lemma_text_worth,
    one_meets, plain, tells, tests, there, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Fraction;
#[cfg(verus_keep_ghost)]
use crate::words::Kind;
use crate::words::{Case, Dialect, Truth};

#[cfg(verus_keep_ghost)]
verus! {

// What it means -------------------------------------------------------------------------------
/// What the first match of a pattern in the text of a value holds in a group: nothing where
/// nothing matches, and where the match leaves the group out.
pub open spec fn taken(pattern: Text, inner: Text, v: Value) -> Value {
    if one(v) is Missing || one(v) is List {
        Value::Missing
    } else {
        match regex_matches(
            Dialect::Oniguruma,
            pattern,
            Seq::empty(),
            Case::Exact,
            Asks::First,
            group_text(as_text(one(v))),
        ) {
            Some(found) => if found.len() == 0 {
                Value::Missing
            } else {
                match group_of(found[0], CaptureGroup::Name(inner)) {
                    Some(text) => Value::Str(text),
                    None => Value::Missing,
                }
            },
            None => Value::Missing,
        }
    }
}

/// Whether a text has what `Integer.parseInt` refuses in a number: a point or an exponent.
pub open spec fn has_fraction(v: Value) -> bool {
    as_text(v) matches Some(s) && (contains(s, "."@) || contains(s, "e"@) || contains(s, "E"@))
}

/// The number that a type of a group makes of a text. `int` is a sign and digits, in 32 bits;
/// more digits than 64 bits have are read as the nearest double, which has no 32 bits either.
/// `float` is a number of 32 bits, which no module has: the engine is asked for it.
pub open spec fn numbered(e: Env, to: Number, v: Value) -> Value {
    match to {
        Number::Int => if has_fraction(v) {
            Value::Missing
        } else {
            narrow(Ty::Int, cast(v, Kind::Int, None, Fraction::Missing))
        },
        Number::Real => answer(e, "to a number of 32 bits"@, seq![v]),
    }
}

/// Whether the type of a group takes a text. What a module reads as a number, a `float` takes.
pub open spec fn converts(e: Env, to: Number, v: Value) -> bool {
    there(numbered(e, to, v)) || to is Real && there(cast(v, Kind::Real, None, Fraction::Cut))
}

/// What a group makes of a text.
pub open spec fn made(e: Env, to: Option<Number>, v: Value) -> Value {
    match to {
        None => v,
        Some(to) => numbered(e, to, v),
    }
}

/// The texts that a group has of a value, one of each element that has one.
pub open spec fn texts(pattern: Text, inner: Text, v: Value) -> Seq<Value> {
    present(listed(v).map_values(|x: Value| taken(pattern, inner, x)))
}

/// Whether a text of this group is no number of its type.
pub open spec fn fails(e: Env, pattern: Text, of: Named, v: Value) -> bool {
    of.to matches Some(to) && exists|i: int|
        0 <= i < texts(pattern, of.inner, v).len() && !converts(
            e,
            to,
            #[trigger] texts(pattern, of.inner, v)[i],
        )
}

/// Whether a text of any group is no number of its type: the row then has no column of them.
pub open spec fn spoiled(e: Env, pattern: Text, groups: Seq<Named>, v: Value) -> bool {
    exists|k: int| 0 <= k < groups.len() && fails(e, pattern, #[trigger] groups[k], v)
}

/// What the column of a group has for a value: what the group makes of each of its texts,
/// and nothing where there is none.
pub open spec fn held(e: Env, pattern: Text, groups: Seq<Named>, k: int, v: Value) -> Value {
    let all = present(
        texts(pattern, groups[k].inner, v).map_values(|x: Value| made(e, groups[k].to, x)),
    );
    if spoiled(e, pattern, groups, v) || all.len() == 0 {
        Value::Missing
    } else {
        one(Value::List(all))
    }
}

// A call of capture ---------------------------------------------------------------------------
/// The call that takes the group of the first match.
spec fn captures(pattern: Text, inner: Text) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Oniguruma),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Name(inner)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// It is read as that.
#[verifier::spinoff_prover]
proof fn lemma_captures_read(
    j: formal::Json,
    pattern: Text,
    inner: Text,
    deep: nat,
    f: means::Function,
)
    requires
        get(j, "call"@) == Some(formal::Json::Str("capture"@)),
        get(j, "pattern"@) == Some(formal::Json::Str(pattern)),
        get(j, "dialect"@) == Some(Dialect::Oniguruma.formal()),
        get(j, "case"@) == Some(Case::Exact.formal()),
        get(j, "group"@) == Some(formal::Json::Str(inner)),
        get(j, "all"@) is None,
        get(j, "flags"@) is None,
        get(j, "no_match"@) is None,
        get(j, "max"@) is None,
        inner != "named"@,
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f == captures(pattern, inner),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture"];
    Dialect::Oniguruma.lemma_reads();
    Case::Exact.lemma_reads();
    reveal(form::function_form);
    reveal(form::capture_form);
}

/// Such a call gives what the group takes.
proof fn lemma_captures(
    e: Env,
    pattern: Text,
    inner: Text,
    v: Value,
    of: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, captures(pattern, inner), seq![v], false, of) == Ok::<Value, Stop>(
            taken(pattern, inner, v),
        ),
{
    reveal(call);
    reveal(function);
    lemma_one_again(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
    assert(some_missing(own) <==> one(v) is Missing);
    assert(some_list(own, 0) <==> one(v) is List);
}

/// The draft is that call, one option written after the other.
#[verifier::spinoff_prover]
proof fn lemma_captures_made(
    parts: Seq<formal::Json>,
    r: Term,
    given: Seq<Term>,
    pattern: Text,
    inner: Text,
)
    requires
        parts.len() == 5,
        parts[0] == crate::made::call_json("capture"@, each(given)),
        put_in(parts[0], "pattern"@, formal::Json::Str(pattern), parts[1]),
        put_in(parts[1], "dialect"@, Dialect::Oniguruma.formal(), parts[2]),
        put_in(parts[2], "case"@, Case::Exact.formal(), parts[3]),
        put_in(parts[3], "group"@, formal::Json::Str(inner), parts[4]),
        r.formal() == parts[4],
        inner != "named"@,
    ensures
        plainly(r.formal()),
        made_call(r, captures(pattern, inner), given),
{
    letters!["call" "args" "lists" "field" "const" "pattern" "dialect" "case" "group" "all" "flags" "no_match" "max" "row"];
    lemma_calls("capture"@, each(given));
    assert(crate::called::calls(parts[1], "capture"@, each(given)));
    assert(crate::called::calls(parts[2], "capture"@, each(given)));
    assert(crate::called::calls(parts[3], "capture"@, each(given)));
    assert(crate::called::calls(parts[4], "capture"@, each(given)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == captures(pattern, inner)
        && crate::made::terms_say(each(given), xs)) by {
        let deep = lemma_called(r.formal(), "capture"@, each(given), x);
        lemma_captures_read(r.formal(), pattern, inner, deep, x->Call_0);
    }
}

} // verus!

/// What a group of a pattern holds in the first match in one text.
#[verus_spec(r =>
    requires
        inner@ != "named"@,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, taken(pattern@, inner@, v)),
)]
fn capture(of: Term, pattern: &str, inner: &str) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("capture", args);
    proof_decl! { let ghost a = bare.formal(); }
    let with_pattern = bare.with("pattern", pattern);
    proof_decl! { let ghost b = with_pattern.formal(); }
    let with_dialect = with_pattern.with("dialect", Dialect::Oniguruma);
    proof_decl! { let ghost c = with_dialect.formal(); }
    let with_case = with_dialect.with("case", Case::Exact);
    proof_decl! { let ghost d = with_case.formal(); }
    let r = with_case.with("group", inner);
    proof! {
        assert(given =~= seq![of]);
        lemma_captures_made(seq![a, b, c, d, r.formal()], r, given, pattern@, inner@);
        let f = captures(pattern@, inner@);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, taken(pattern@, inner@, v)) by {
            let u = taken(pattern@, inner@, v);
            assert forall|own: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, seq![v], false, own) == Ok::<Value, Stop>(u) by {
                lemma_captures(w.env, pattern@, inner@, v, own);
            }
            assert(comes_out(w.env, f, seq![v], u));
            lemma_call_worth(w, r, f, given, at, seq![v], u);
        }
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

// The texts of a group --------------------------------------------------------------------------
/// What the term of a group's texts is worth: of a value that is no list the one text, and else
/// the list of them.
spec fn found_of(one: bool, pattern: Text, inner: Text, v: Value) -> Value {
    if one {
        taken(pattern, inner, v)
    } else {
        over_each(v, |x: Value| taken(pattern, inner, x))
    }
}

/// The elements of a value, none of one that is missing.
spec fn within(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(v)
    }
}

/// A text is what a group has.
proof fn lemma_taken(pattern: Text, inner: Text, v: Value)
    ensures
        taken(pattern, inner, v) is Str || taken(pattern, inner, v) is Missing,
{
}

/// One value that is not missing stays, and one that is does not.
proof fn lemma_present_one(v: Value)
    ensures
        present(seq![v]) == if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![v].drop_last() =~= Seq::<Value>::empty());
    assert(present(seq![v]) =~= if v is Missing {
        Seq::<Value>::empty()
    } else {
        seq![v]
    });
}

/// The elements of such a term are the texts of the group, each a text.
proof fn lemma_found(one: bool, pattern: Text, inner: Text, v: Value)
    requires
        one ==> !(v is List),
    ensures
        within(found_of(one, pattern, inner, v)) == texts(pattern, inner, v),
        forall|i: int|
            0 <= i < texts(pattern, inner, v).len() ==> #[trigger] texts(
                pattern,
                inner,
                v,
            )[i] is Str,
{
    let f = |x: Value| taken(pattern, inner, x);
    let all = listed(v).map_values(f);
    let t = taken(pattern, inner, v);
    if !(v is List) {
        assert(all =~= seq![t]);
        lemma_present_one(t);
    }
    all.lemma_filter_len(|x: Value| !(x is Missing));
    assert forall|i: int| 0 <= i < present(all).len() implies #[trigger] present(all)[i] is Str by {
        let x = present(all)[i];
        assert(present(all).contains(x));
        lemma_present_from(all, x);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == x;
        lemma_taken(pattern, inner, listed(v)[k]);
    }
}

/// What stays of some values is one of them, and not missing.
proof fn lemma_present_from(all: Seq<Value>, x: Value)
    requires
        present(all).contains(x),
    ensures
        all.contains(x),
        !(x is Missing),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let rest = all.drop_last();
        if present(rest).contains(x) {
            lemma_present_from(rest, x);
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
            assert(all[i] == x);
        } else {
            let i = choose|i: int| 0 <= i < present(all).len() && present(all)[i] == x;
            if i < present(rest).len() {
                assert(present(rest)[i] == x);
            }
            assert(all[all.len() - 1] == x);
        }
    }
}

} // verus!

/// The name that an element of a list has in the terms here.
#[verus_verify]
const EACH: &str = "v";

/// The texts of a group of a value.
#[verus_spec(r =>
    requires
        inner@ != "named"@,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> worth(w, r, at, found_of(one, pattern@, inner@, v)),
)]
fn found(of: &Term, one: bool, pattern: &str, inner: &str) -> Term {
    let same = of.again();
    proof_decl! { let ghost read = same; }
    if one {
        let r = capture(same, pattern, inner);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(w, r, at, found_of(one, pattern@, inner@, v)) by {
                assert(worth(w, read, at, v));
            }
        }
        return r;
    }
    let element = Term::element(EACH);
    proof_decl! { let ghost each_one = element; }
    let make = capture(element, pattern, inner);
    proof_decl! { let ghost makes = make; }
    let r = mapped(same, EACH, make);
    proof! {
        let f = |x: Value| taken(pattern@, inner@, x);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(w, r, at, found_of(one, pattern@, inner@, v)) by {
            assert(worth(w, read, at, v));
            assert forall|i: int| !(v is Missing) && 0 <= i < listed(v).len() implies worth(
                w, makes, at.element(0, EACH@, #[trigger] listed(v)[i]), f(listed(v)[i]),
            ) by {
                lemma_element_worth(w, each_one, at, EACH@, 0, listed(v)[i]);
            }
            lemma_mapped_worth(w, r, read, EACH@, makes, at, v, f);
        }
    }
    r
}

// The number of a text -----------------------------------------------------------------------------
#[cfg(verus_keep_ghost)]
verus! {

/// What [`number_of`] promises: the number that a type makes of the element, which is a text,
/// and whether the type takes it.
spec fn numbers(r: (Term, Predicate), to: Number) -> bool {
    &&& plainly(r.0.formal())
    &&& forall|w: World, at: Scope, n: nat, s: Text|
        admits(w.module, w.env) ==> #[trigger] worth(
            w,
            r.0,
            at.element(n, EACH@, Value::Str(s)),
            numbered(w.env, to, Value::Str(s)),
        )
    &&& forall|w: World, at: Scope, n: nat, s: Text, p: means::Predicate|
        admits(w.module, w.env) && says(r.1.formal(), p) ==> #[trigger] tells(
            w,
            p,
            at.element(n, EACH@, Value::Str(s)),
            converts(w.env, to, Value::Str(s)),
        )
}

} // verus!

/// A whole number of 32 bits.
#[verus_spec(r =>
    ensures
        numbers(r, Number::Int),
)]
fn whole_of() -> (Term, Predicate) {
    let element = Term::element(EACH);
    proof_decl! { let ghost each_one = element; }
    let same = element.again();
    proof_decl! { let ghost read = same; }
    let marks = vec![Term::text("."), Term::text("e"), Term::text("E")];
    proof_decl! { let ghost given = marks@; }
    let op = Op::Contains(Choice::of(Case::Exact));
    // `Integer.parseInt`: `5.0` and `1e3` are none.
    let broken = Predicate::test(element, op, marks, Truth::False);
    proof_decl! { let ghost test = broken; }
    let cut = whole_number(same);
    proof_decl! { let ghost counted = cut; }
    let whole = of_an_integer(cut);
    proof_decl! { let ghost narrow_one = whole; }
    let none = Term::constant(Constant::Missing);
    proof_decl! { let ghost nothing = none; }
    let cases = vec![(broken, none)];
    proof! { assert(cases@ =~= seq![(test, nothing)]); }
    let r = Term::choose(cases, Some(whole));
    let fits = Predicate::present(r.again());
    proof! {
        assert forall|w: World, at: Scope, n: nat, s: Text| true implies #[trigger] worth(
            w, r, at.element(n, EACH@, Value::Str(s)), numbered(w.env, Number::Int, Value::Str(s)),
        ) by {
            let here = at.element(n, EACH@, Value::Str(s));
            lemma_element_worth(w, each_one, at, EACH@, n, Value::Str(s));
            assert(worth(w, read, here, Value::Str(s)));
            lemma_constant_worth(w, Constant::Missing, nothing, here);
            lemma_whole_worth(w, r, test, op, each_one, given, counted, narrow_one, nothing, here, s);
        }
        assert forall|w: World, at: Scope, n: nat, s: Text, p: means::Predicate| admits(w.module, w.env) && says(fits.formal(), p)
            implies #[trigger] tells(w, p, at.element(n, EACH@, Value::Str(s)), converts(w.env, Number::Int, Value::Str(s))) by {
            let here = at.element(n, EACH@, Value::Str(s));
            let x = p->Present_0;
            assert(says_term(r.formal(), x));
            assert(worth(w, r, here, numbered(w.env, Number::Int, Value::Str(s))));
            lemma_present_tells(w, x, here, numbered(w.env, Number::Int, Value::Str(s)));
        }
    }
    (r, fits)
}

/// A number of 32 bits that may have a fraction.
#[verus_spec(r =>
    ensures
        numbers(r, Number::Real),
)]
fn real_of() -> (Term, Predicate) {
    let element = Term::element(EACH);
    proof_decl! { let ghost each_one = element; }
    // Of 32 bits, which a module has no number for. What is a number at all, it can say.
    let same = element.again();
    proof_decl! { let ghost read = same; }
    let args = vec![element];
    proof_decl! { let ghost given = args@; }
    let asked = pure("to a number of 32 bits", args);
    proof_decl! { let ghost question = asked; }
    let r = Term::boxed(asked);
    let wide = number(same);
    proof_decl! { let ghost cast_one = wide; }
    let (a, b) = (Predicate::present(wide), Predicate::present(r.again()));
    proof_decl! { let ghost parts = seq![a, b]; }
    let of = vec![a, b];
    proof! { assert(of@ =~= parts); }
    let fits = Predicate::some_of(of);
    proof! {
        assert(given =~= seq![each_one]);
        lemma_plain_box(question, r, given);
        assert forall|w: World, at: Scope, n: nat, s: Text| admits(w.module, w.env) implies #[trigger] worth(
            w, r, at.element(n, EACH@, Value::Str(s)), numbered(w.env, Number::Real, Value::Str(s)),
        ) by {
            lemma_element_worth(w, each_one, at, EACH@, n, Value::Str(s));
            lemma_real_worth(w, r, each_one, at.element(n, EACH@, Value::Str(s)), Value::Str(s));
        }
        assert forall|w: World, at: Scope, n: nat, s: Text, p: means::Predicate| admits(w.module, w.env) && says(fits.formal(), p)
            implies #[trigger] tells(w, p, at.element(n, EACH@, Value::Str(s)), converts(w.env, Number::Real, Value::Str(s))) by {
            let here = at.element(n, EACH@, Value::Str(s));
            let v = Value::Str(s);
            lemma_element_worth(w, each_one, at, EACH@, n, v);
            assert(worth(w, read, here, v));
            assert(worth(w, cast_one, here, cast(v, Kind::Real, None, Fraction::Cut)));
            assert(worth(w, r, here, numbered(w.env, Number::Real, v)));
            lemma_either_there(w, p, a, b, cast_one, r, here, cast(v, Kind::Real, None, Fraction::Cut), numbered(w.env, Number::Real, v));
        }
    }
    (r, fits)
}

/// The number that a type makes of the element, and whether the type takes it.
#[verus_spec(r =>
    ensures
        numbers(r, to),
)]
fn number_of(to: Number) -> (Term, Predicate) {
    match to {
        Number::Int => whole_of(),
        Number::Real => real_of(),
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The element of a list by its name is that element.
proof fn lemma_element_worth(w: World, x: Term, at: Scope, name: Text, n: nat, v: Value)
    requires
        forall|t: means::Term| #[trigger]
            says_term(x.formal(), t) ==> t == means::Term::Element(name),
    ensures
        worth(w, x, at.element(n, name, v), v),
{
    assert forall|t: means::Term| #[trigger] says_term(x.formal(), t) implies crate::told::gives(
        w,
        t,
        at.element(n, name, v),
        v,
    ) by {
        lemma_plain_gives(w, t, at.element(n, name, v), v);
    }
}

/// One of two terms has a value.
#[verifier::spinoff_prover]
proof fn lemma_either_there(
    w: World,
    p: means::Predicate,
    a: Predicate,
    b: Predicate,
    x: Term,
    y: Term,
    at: Scope,
    v: Value,
    u: Value,
)
    requires
        p matches means::Predicate::Any(ps) && crate::made::each_says(seq![a, b], ps),
        forall|q: means::Predicate| #[trigger]
            says(a.formal(), q) ==> (q matches means::Predicate::Present(z, empty) && says_term(
                x.formal(),
                z,
            ) && empty == means::Choice::Set(false)),
        forall|q: means::Predicate| #[trigger]
            says(b.formal(), q) ==> (q matches means::Predicate::Present(z, empty) && says_term(
                y.formal(),
                z,
            ) && empty == means::Choice::Set(false)),
        worth(w, x, at, v),
        worth(w, y, at, u),
    ensures
        tells(w, p, at, there(v) || there(u)),
{
    let ps = p->Any_0;
    let parts = seq![a, b];
    assert(parts[0] == a && parts[1] == b);
    let hold = seq![there(v), there(u)];
    assert(says(parts[0].formal(), ps[0]));
    assert(says(parts[1].formal(), ps[1]));
    lemma_present_tells(w, ps[0]->Present_0, at, v);
    lemma_present_tells(w, ps[1]->Present_0, at, u);
    assert(hold[0] == there(v) && hold[1] == there(u));
    lemma_any_tells(w, ps, at, hold);
}

/// A box that the engine answers for the element has its answer.
proof fn lemma_real_worth(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        admits(w.module, w.env),
        plainly(of.formal()),
        worth(w, of, at, v),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> asks(x, "to a number of 32 bits"@, seq![of]),
    ensures
        worth(w, r, at, answer(w.env, "to a number of 32 bits"@, seq![v])),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(
        w,
        x,
        at,
        answer(w.env, "to a number of 32 bits"@, seq![v]),
    ) by {
        lemma_asks_worth(w, x, "to a number of 32 bits"@, seq![of], at, seq![v]);
    }
}

/// Whether a text has one of some marks, as the module compares them.
#[verifier::spinoff_prover]
proof fn lemma_marks(
    w: World,
    at: Scope,
    test: Predicate,
    op: Op,
    of: Term,
    marks: Seq<Term>,
    s: Text,
    p: means::Predicate,
)
    requires
        op matches Op::Contains(c) && c.formal() == Case::Exact.formal(),
        compares(test.formal(), of.formal(), op, each(marks), Truth::False.formal()),
        says(test.formal(), p),
        worth(w, of, at, Value::Str(s)),
        marks.len() == 3,
        worth(w, marks[0], at, Value::Str("."@)),
        worth(w, marks[1], at, Value::Str("e"@)),
        worth(w, marks[2], at, Value::Str("E"@)),
    ensures
        tells(w, p, at, has_fraction(Value::Str(s))),
{
    let values = each(marks);
    lemma_usual(test.formal(), of.formal(), op, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    let all = seq![Value::Str("."@), Value::Str("e"@), Value::Str("E"@)];
    assert(values->List_0.len() == 3);
    assert forall|i: int| 0 <= i < 3 implies values->List_0[i] == (
    #[trigger] marks[i]).formal() by {}
    assert(tests(p, of, op, marks));
    lemma_tests_tell(w, p, of, op, marks, at, Value::Str(s), all);
    let t = p->Test_0;
    let (own, e) = (w.module.tokenizers, w.env);
    Case::Exact.lemma_reads();
    assert(opentide_semantics::env::taken(e, t.case) == Case::Exact);
    assert(t.op is Contains);
    lemma_marked(e, own, s);
}

/// One of the three marks is in a text where one comparison says so.
proof fn lemma_marked(e: Env, own: Map<Text, Text>, s: Text)
    ensures
        one_meets(
            e,
            own,
            means::Op::Contains,
            Case::Exact,
            Value::Str(s),
            seq![Value::Str("."@), Value::Str("e"@), Value::Str("E"@)],
        ) == has_fraction(Value::Str(s)),
{
    hide(compare);
    let all = seq![Value::Str("."@), Value::Str("e"@), Value::Str("E"@)];
    let same = plain(means::Op::Contains, Case::Exact);
    let v = Value::Str(s);
    lemma_contained(e, own, s, "."@);
    lemma_contained(e, own, s, "e"@);
    lemma_contained(e, own, s, "E"@);
    assert(listed(one(v)) =~= seq![v]);
    assert(all[0] == Value::Str("."@) && all[1] == Value::Str("e"@) && all[2] == Value::Str("E"@));
    if has_fraction(v) {
        let j = if contains(s, "."@) {
            0int
        } else if contains(s, "e"@) {
            1
        } else {
            2
        };
        assert(compare(e, own, same, listed(one(v))[0], all[j]) is True);
    } else {
        assert forall|i: int, j: int| 0 <= i < listed(one(v)).len() && 0 <= j < all.len() implies !(
        #[trigger] compare(e, own, same, listed(one(v))[i], all[j]) is True) by {
            assert(j == 0 || j == 1 || j == 2);
        }
    }
}

/// One text in another, as the module compares them.
proof fn lemma_contained(e: Env, own: Map<Text, Text>, s: Text, x: Text)
    ensures
        (compare(
            e,
            own,
            plain(means::Op::Contains, Case::Exact),
            Value::Str(s),
            Value::Str(x),
        ) is True) == contains(s, x),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    lemma_one_is_settled(Value::Str(s));
    reveal(compare);
    reveal(on_texts);
}

/// The whole number of a text is worth what [`numbered`] says.
#[verifier::spinoff_prover]
proof fn lemma_whole_worth(
    w: World,
    r: Term,
    test: Predicate,
    op: Op,
    of: Term,
    marks: Seq<Term>,
    cut: Term,
    whole: Term,
    none: Term,
    at: Scope,
    s: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, otherwise) && cases_say(
                seq![(test, none)],
                ps,
            ) && match otherwise {
                Some(y) => says_term(whole.formal(), *y),
                None => false,
            }),
        op matches Op::Contains(c) && c.formal() == Case::Exact.formal(),
        compares(test.formal(), of.formal(), op, each(marks), Truth::False.formal()),
        marks.len() == 3,
        forall|x: means::Term| #[trigger]
            says_term(marks[0].formal(), x) ==> x == means::Term::Const(Value::Str("."@)),
        forall|x: means::Term| #[trigger]
            says_term(marks[1].formal(), x) ==> x == means::Term::Const(Value::Str("e"@)),
        forall|x: means::Term| #[trigger]
            says_term(marks[2].formal(), x) ==> x == means::Term::Const(Value::Str("E"@)),
        worth(w, none, at, Value::Missing),
        worth(w, of, at, Value::Str(s)),
        worth(w, cut, at, cast(Value::Str(s), Kind::Int, None, Fraction::Missing)),
        cut_to(cut, whole),
    ensures
        worth(w, r, at, numbered(w.env, Number::Int, Value::Str(s))),
{
    let v = Value::Str(s);
    let n = cast(v, Kind::Int, None, Fraction::Missing);
    lemma_text_worth(w, marks[0], at, "."@);
    lemma_text_worth(w, marks[1], at, "e"@);
    lemma_text_worth(w, marks[2], at, "E"@);
    assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(
        w,
        p,
        at,
        has_fraction(v),
    ) by {
        lemma_marks(w, at, test, op, of, marks, s, p);
    }
    assert(n is Int || n is Missing);
    assert(worth(w, whole, at, narrow(Ty::Int, n)));
    lemma_choose_else_one(
        w,
        r,
        test,
        none,
        whole,
        at,
        has_fraction(v),
        Value::Missing,
        narrow(Ty::Int, n),
    );
}

} // verus!

// The column of a group ----------------------------------------------------------------------------
/// Whether a text of a group is no number of its type.
#[verus_spec(r =>
    requires
        group.to == Some(to),
        group.inner@ != "named"@,
    ensures
        forall|w: World, at: Scope, v: Value, p: means::Predicate| #![trigger worth(w, *of, at, v), says(r.formal(), p)]
            admits(w.module, w.env) && (one ==> !(v is List)) && worth(w, *of, at, v) && says(r.formal(), p)
                ==> tells(w, p, at, fails(w.env, pattern@, group.says(), v)),
)]
fn failing(of: &Term, one: bool, pattern: &str, group: &Group, to: Number) -> Predicate {
    let texts_of = found(of, one, pattern, &group.inner);
    proof_decl! { let ghost all = texts_of; }
    let (_, fits) = number_of(to);
    proof_decl! { let ghost takes = fits; }
    let settled = Predicate::settle(fits);
    proof_decl! { let ghost settles = settled; }
    let not = Predicate::not(settled);
    proof_decl! { let ghost refuses = not; }
    let r = Predicate::some(texts_of, EACH, not);
    proof! {
        assert forall|w: World, at: Scope, v: Value, p: means::Predicate| #![trigger worth(w, *of, at, v), says(r.formal(), p)]
            admits(w.module, w.env) && (one ==> !(v is List)) && worth(w, *of, at, v) && says(r.formal(), p)
                implies tells(w, p, at, fails(w.env, pattern@, group.says(), v)) by {
            lemma_failing(w, p, all, takes, settles, refuses, one, pattern@, group.says(), to, at, v);
        }
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

/// Of no value, no element is so.
proof fn lemma_some_of_none(w: World, x: means::Term, name: Text, q: means::Predicate, at: Scope)
    requires
        crate::told::gives(w, x, at, Value::Missing),
    ensures
        tells(w, means::Predicate::Some(x, name, Box::new(q)), at, false),
{
    reveal(tells);
    reveal(crate::told::gives);
    reveal(over_elements);
    let p = means::Predicate::Some(x, name, Box::new(q));
    assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (pred(
        w,
        p,
        here,
    ) matches Ok(t) && !(t is True)) by {
        opentide_semantics::spelled::lemma_pred(w, p, here);
        assert(crate::told::alike(here.part(0), at));
    }
}

/// What that test tells.
#[verifier::spinoff_prover]
proof fn lemma_failing(
    w: World,
    p: means::Predicate,
    all: Term,
    fits: Predicate,
    settled: Predicate,
    not: Predicate,
    one: bool,
    pattern: Text,
    of: Named,
    to: Number,
    at: Scope,
    v: Value,
)
    requires
        of.to == Some(to),
        one ==> !(v is List),
        admits(w.module, w.env),
        worth(w, all, at, found_of(one, pattern, of.inner, v)),
        p matches means::Predicate::Some(x, element, q) && says_term(all.formal(), x) && element
            == EACH@ && says(not.formal(), *q),
        forall|q: means::Predicate| #[trigger]
            says(not.formal(), q) ==> (q matches means::Predicate::Not(t) && says(
                settled.formal(),
                *t,
            )),
        forall|q: means::Predicate| #[trigger]
            says(settled.formal(), q) ==> (q matches means::Predicate::Settle(t) && says(
                fits.formal(),
                *t,
            )),
        forall|w: World, at: Scope, n: nat, s: Text, p: means::Predicate|
            admits(w.module, w.env) && says(fits.formal(), p) ==> #[trigger] tells(
                w,
                p,
                at.element(n, EACH@, Value::Str(s)),
                converts(w.env, to, Value::Str(s)),
            ),
    ensures
        tells(w, p, at, fails(w.env, pattern, of, v)),
{
    hide(converts);
    hide(taken);
    let (x, q) = (p->Some_0, p->Some_2);
    let u = found_of(one, pattern, of.inner, v);
    let ts = texts(pattern, of.inner, v);
    lemma_found(one, pattern, of.inner, v);
    let hold = |t: Value| !converts(w.env, to, t);
    let t = q->Not_0;
    let inner = t->Settle_0;
    assert(says(not.formal(), *q));
    assert(says(settled.formal(), *t));
    assert(says(fits.formal(), *inner));
    if u is Missing {
        lemma_some_of_none(w, x, EACH@, *q, at);
    } else {
        assert forall|i: int, here: Scope|
            0 <= i < listed(u).len() && crate::told::alike(here, at) implies tells(
            w,
            *q,
            #[trigger] here.element(i as nat, EACH@, listed(u)[i]),
            hold(listed(u)[i]),
        ) by {
            let one_text = listed(u)[i];
            assert(one_text == ts[i]);
            assert(one_text is Str);
            let there_is = here.element(i as nat, EACH@, Value::Str(one_text->Str_0));
            assert(tells(w, *inner, there_is, converts(w.env, to, one_text)));
            lemma_not_tells(w, *inner, there_is, converts(w.env, to, one_text));
        }
        lemma_some_tells(w, x, EACH@, *q, at, u, hold);
    }
    assert((!(u is Missing) && exists|i: int|
        0 <= i < listed(u).len() && hold(#[trigger] listed(u)[i])) == fails(w.env, pattern, of, v))
        by {
        if !(u is Missing) {
            assert(listed(u) == ts);
            if fails(w.env, pattern, of, v) {
                let i = choose|i: int| 0 <= i < ts.len() && !converts(w.env, to, #[trigger] ts[i]);
                assert(hold(listed(u)[i]));
            }
        }
    }
}

} // verus!

/// A term where it has an element, and else nothing.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && all_there(v)
            ==> worth(w, r, at, if within(v).len() == 0 { Value::Missing } else { v }),
)]
fn where_some(of: Term) -> Term {
    let same = of.again();
    proof_decl! { let ghost (given, read) = (of, same); }
    let element = Term::element(EACH);
    proof_decl! { let ghost each_one = element; }
    let is_there = Predicate::present(element);
    proof_decl! { let ghost inner = is_there; }
    let any = Predicate::some(same, EACH, is_there);
    proof_decl! { let ghost test = any; }
    let cases = vec![(any, of)];
    proof! { assert(cases@ =~= seq![(test, given)]); }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, given, at, v) && all_there(v)
            implies worth(w, r, at, if within(v).len() == 0 { Value::Missing } else { v }) by {
            assert(worth(w, read, at, v));
            assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(w, p, at, within(v).len() > 0) by {
                lemma_some_there(w, p, read, inner, each_one, at, v);
            }
            lemma_choose_one(w, r, test, given, at, within(v).len() > 0, v);
        }
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether each element of a value is a value.
spec fn all_there(v: Value) -> bool {
    forall|i: int| 0 <= i < within(v).len() ==> there(#[trigger] within(v)[i])
}

/// The test whether a value has an element.
#[verifier::spinoff_prover]
proof fn lemma_some_there(
    w: World,
    p: means::Predicate,
    of: Term,
    inner: Predicate,
    each_one: Term,
    at: Scope,
    v: Value,
)
    requires
        worth(w, of, at, v),
        all_there(v),
        p matches means::Predicate::Some(x, element, q) && says_term(of.formal(), x) && element
            == EACH@ && says(inner.formal(), *q),
        forall|q: means::Predicate| #[trigger]
            says(inner.formal(), q) ==> (q matches means::Predicate::Present(z, empty) && says_term(
                each_one.formal(),
                z,
            ) && empty == means::Choice::Set(false)),
        forall|t: means::Term| #[trigger]
            says_term(each_one.formal(), t) ==> t == means::Term::Element(EACH@),
    ensures
        tells(w, p, at, within(v).len() > 0),
{
    let (x, q) = (p->Some_0, p->Some_2);
    if v is Missing {
        lemma_some_of_none(w, x, EACH@, *q, at);
    } else {
        let hold = |t: Value| there(t);
        assert(says(inner.formal(), *q));
        assert forall|i: int, here: Scope|
            0 <= i < listed(v).len() && crate::told::alike(here, at) implies tells(
            w,
            *q,
            #[trigger] here.element(i as nat, EACH@, listed(v)[i]),
            hold(listed(v)[i]),
        ) by {
            let t = listed(v)[i];
            lemma_element_worth(w, each_one, here, EACH@, i as nat, t);
            lemma_present_tells(w, q->Present_0, here.element(i as nat, EACH@, t), t);
        }
        lemma_some_tells(w, x, EACH@, *q, at, v, hold);
        if within(v).len() > 0 {
            assert(there(within(v)[0]));
            assert(hold(listed(v)[0]));
        }
    }
}

/// **The premise on the engine**: what it answers of a text as a number of 32 bits is one value
/// or none.
pub open spec fn answers_numbers(e: Env) -> bool {
    forall|s: Text|
        !(#[trigger] numbered(e, Number::Real, Value::Str(s)) is List) && !(numbered(
            e,
            Number::Real,
            Value::Str(s),
        ) is Map)
}

/// What the terms of a group make of a value.
spec fn made_of(e: Env, one: bool, pattern: Text, of: Named, v: Value) -> Value {
    let all = found_of(one, pattern, of.inner, v);
    match of.to {
        None => all,
        Some(to) => over_each(all, |x: Value| numbered(e, to, x)),
    }
}

/// The same, and nothing where no text is.
spec fn full_of(e: Env, one: bool, pattern: Text, of: Named, v: Value) -> Value {
    let all = made_of(e, one, pattern, of, v);
    if !(one && of.to is None) && within(all).len() == 0 {
        Value::Missing
    } else {
        all
    }
}

/// What a group makes of its texts.
spec fn makes(e: Env, pattern: Text, of: Named, v: Value) -> Seq<Value> {
    present(texts(pattern, of.inner, v).map_values(|x: Value| made(e, of.to, x)))
}

/// What is made of a text is one value, or none.
proof fn lemma_numbered(e: Env, to: Number, s: Text)
    requires
        answers_numbers(e),
    ensures
        !(numbered(e, to, Value::Str(s)) is List),
        !(numbered(e, to, Value::Str(s)) is Map),
        to is Int ==> numbered(e, to, Value::Str(s)) is Int || numbered(
            e,
            to,
            Value::Str(s),
        ) is Missing,
{
}

/// None of some values is missing, so all stay.
proof fn lemma_present_all(a: Seq<Value>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Missing),
    ensures
        present(a) == a,
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let rest = a.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Missing) by {
            assert(rest[i] == a[i]);
        }
        lemma_present_all(rest);
        assert(!(a[a.len() - 1] is Missing));
        assert(rest.push(a.last()) =~= a);
    } else {
        assert(present(a) =~= a);
    }
}

/// Each element of what the terms make is one value that is there.
#[verifier::spinoff_prover]
proof fn lemma_made_of(e: Env, one: bool, pattern: Text, of: Named, v: Value)
    requires
        answers_numbers(e),
        one ==> !(v is List),
    ensures
        within(made_of(e, one, pattern, of, v)) == makes(e, pattern, of, v),
        all_there(made_of(e, one, pattern, of, v)),
        forall|i: int|
            0 <= i < makes(e, pattern, of, v).len() ==> !(#[trigger] makes(
                e,
                pattern,
                of,
                v,
            )[i] is List) && !(makes(e, pattern, of, v)[i] is Map) && !(makes(
                e,
                pattern,
                of,
                v,
            )[i] is Missing),
{
    hide(taken);
    hide(numbered);
    let ts = texts(pattern, of.inner, v);
    let all = found_of(one, pattern, of.inner, v);
    let f = |x: Value| made(e, of.to, x);
    lemma_found(one, pattern, of.inner, v);
    let out = ts.map_values(f);
    assert forall|i: int| 0 <= i < present(out).len() implies !(#[trigger] present(out)[i] is List)
        && !(present(out)[i] is Map) && !(present(out)[i] is Missing) by {
        let x = present(out)[i];
        assert(present(out).contains(x));
        lemma_present_from(out, x);
        let k = choose|k: int| 0 <= k < out.len() && out[k] == x;
        assert(ts[k] is Str);
        if let Some(to) = of.to {
            lemma_numbered(e, to, ts[k]->Str_0);
        }
    }
    match of.to {
        None => {
            assert(out =~= ts);
            lemma_present_all(ts);
        },
        Some(to) => {
            let g = |x: Value| numbered(e, to, x);
            if all is Missing {
                assert(out =~= Seq::<Value>::empty());
                reveal(Seq::filter);
                assert(present(out) =~= Seq::<Value>::empty());
            } else {
                assert(listed(all) == ts);
                assert(ts.map_values(g) =~= out);
            }
        },
    }
}

/// What the terms of a group make is what [`held`] says of a value that spoils nothing.
#[verifier::spinoff_prover]
proof fn lemma_full(e: Env, single: bool, pattern: Text, of: Named, v: Value)
    requires
        answers_numbers(e),
        single ==> !(v is List),
    ensures
        one(full_of(e, single, pattern, of, v)) == if makes(e, pattern, of, v).len() == 0 {
            Value::Missing
        } else {
            one(Value::List(makes(e, pattern, of, v)))
        },
        fails(e, pattern, of, v) && single ==> full_of(e, single, pattern, of, v) is Missing,
        full_of(e, single, pattern, of, v) is Missing <==> makes(e, pattern, of, v).len() == 0,
{
    hide(taken);
    hide(numbered);
    let all = made_of(e, single, pattern, of, v);
    let ms = makes(e, pattern, of, v);
    let ts = texts(pattern, of.inner, v);
    lemma_made_of(e, single, pattern, of, v);
    lemma_found(single, pattern, of.inner, v);
    if single && of.to is None {
        assert(all is Str || all is Missing) by {
            lemma_taken(pattern, of.inner, v);
        }
        if all is Str {
            assert(ms =~= seq![all]);
            assert(Value::List(ms)->List_0[0] == all);
            assert(one(all) == all);
            assert(one(Value::List(ms)) == one(ms[0]));
        }
    } else if ms.len() > 0 {
        assert(all is List);
        assert(all->List_0 == ms);
    }
    if single && fails(e, pattern, of, v) {
        let to = of.to->0;
        let i = choose|i: int| 0 <= i < ts.len() && !converts(e, to, #[trigger] ts[i]);
        lemma_taken(pattern, of.inner, v);
        assert(ts =~= seq![ts[0]]);
        assert(i == 0);
        let out = ts.map_values(|x: Value| made(e, of.to, x));
        assert(out =~= seq![numbered(e, to, ts[0])]);
        lemma_numbered(e, to, ts[0]->Str_0);
        assert(!there(numbered(e, to, ts[0])));
        lemma_present_one(numbered(e, to, ts[0]));
        assert(ms.len() == 0);
    }
}

} // verus!

/// What a group makes of its texts, whatever the other groups do.
#[verus_spec(r =>
    requires
        group.inner@ != "named"@,
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
            && answers_numbers(w.env) && (one ==> !(v is List))
                ==> worth(w, r, at, full_of(w.env, one, pattern@, group.says(), v)),
)]
fn whole_group(of: &Term, one: bool, pattern: &str, group: &Group) -> Term {
    let all = found(of, one, pattern, &group.inner);
    proof_decl! { let ghost (texts_of, named) = (all, group.says()); }
    let Some(to) = group.to else {
        if one {
            return all;
        }
        let r = where_some(all);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
                && answers_numbers(w.env) && (one ==> !(v is List))
                    implies worth(w, r, at, full_of(w.env, one, pattern@, named, v)) by {
                assert(worth(w, texts_of, at, made_of(w.env, one, pattern@, named, v)));
                lemma_made_of(w.env, one, pattern@, named, v);
            }
        }
        return r;
    };
    let (number, _) = number_of(to);
    proof_decl! { let ghost makes_one = number; }
    let each_made = mapped(all, EACH, number);
    proof_decl! { let ghost made_all = each_made; }
    let r = where_some(each_made);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
            && answers_numbers(w.env) && (one ==> !(v is List))
                implies worth(w, r, at, full_of(w.env, one, pattern@, named, v)) by {
            let u = found_of(one, pattern@, named.inner, v);
            let f = |x: Value| numbered(w.env, to, x);
            assert(worth(w, texts_of, at, u));
            lemma_found(one, pattern@, named.inner, v);
            assert forall|i: int| !(u is Missing) && 0 <= i < listed(u).len() implies worth(
                w, makes_one, at.element(0, EACH@, #[trigger] listed(u)[i]), f(listed(u)[i]),
            ) by {
                let t = listed(u)[i];
                assert(t == texts(pattern@, named.inner, v)[i]);
                assert(t is Str);
                assert(t == Value::Str(t->Str_0));
            }
            lemma_mapped_worth(w, made_all, texts_of, EACH@, makes_one, at, u, f);
            assert(over_each(u, f) == made_of(w.env, one, pattern@, named, v));
            lemma_made_of(w.env, one, pattern@, named, v);
        }
    }
    r
}

/// The column of a group: what it makes of its texts where no text of any group is without its
/// number. `one` is whether the value is never a list.
#[verus_spec(r =>
    requires
        k < read.groups@.len(),
        forall|i: int| 0 <= i < read.groups@.len() ==> (#[trigger] read.groups@[i]).inner@ != "named"@,
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
            && answers_numbers(w.env) && (one ==> !(v is List))
                ==> worth(w, r, at, column_of(w.env, one, read.pattern@, groups_say(read.groups@), k as int, v)),
)]
pub(super) fn column(of: &Term, one: bool, read: &ReadGrok, k: usize) -> Term {
    let full = whole_group(of, one, &read.pattern, &read.groups[k]);
    proof_decl! {
        let ghost whole = full;
        let ghost said = groups_say(read.groups@);
        let ghost mut from: Seq<int> = Seq::empty();
    }
    let mut tests: Vec<Predicate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= read.groups@.len(),
            k < read.groups@.len(),
            said == groups_say(read.groups@),
            forall|i: int| 0 <= i < read.groups@.len() ==> (#[trigger] read.groups@[i]).inner@ != "named"@,
            tests@.len() == from.len(),
            tested(from, said, one, k as int, i as int),
            forall|j: int| 0 <= j < from.len() ==> #[trigger] tests_group(tests@[j], *of, one, read.pattern@, said[from[j]]),
        decreases read.groups@.len() - i,
    ))]
    while i < read.groups.len() {
        // A column of one text has none of its own already, where that is no number.
        let own = one && i == k;
        match read.groups[i].to {
            Some(to) if !own => {
                let test = failing(of, one, &read.pattern, &read.groups[i], to);
                tests.push(test);
                proof! {
                    assert(said[i as int] == read.groups@[i as int].says());
                    lemma_tested(from, said, one, k as int, i as int);
                    from = from.push(i as int);
                }
            }
            _ => {
                proof! { assert(said[i as int] == read.groups@[i as int].says()); }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost all = tests@; }
    if tests.is_empty() {
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
                && answers_numbers(w.env) && (one ==> !(v is List))
                    implies worth(w, full, at, column_of(w.env, one, read.pattern@, said, k as int, v)) by {
                lemma_spoiled(w.env, one, read.pattern@, said, k as int, v, from);
                assert(said[k as int] == read.groups@[k as int].says());
            }
        }
        return full;
    }
    let some = Predicate::some_of(tests);
    proof_decl! { let ghost test = some; }
    let none = Term::constant(Constant::Missing);
    proof_decl! { let ghost nothing = none; }
    let cases = vec![(some, none)];
    proof! { assert(cases@ =~= seq![(test, nothing)]); }
    let r = Term::choose(cases, Some(full));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && admits(w.module, w.env)
            && answers_numbers(w.env) && (one ==> !(v is List))
                implies worth(w, r, at, column_of(w.env, one, read.pattern@, said, k as int, v)) by {
            let own = full_of(w.env, one, read.pattern@, said[k as int], v);
            let spoils = by_others(w.env, read.pattern@, said, from, v);
            lemma_spoiled(w.env, one, read.pattern@, said, k as int, v, from);
            assert(said[k as int] == read.groups@[k as int].says());
            assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(w, p, at, spoils) by {
                lemma_any_fails(w, p, all, *of, one, read.pattern@, said, from, at, v);
            }
            lemma_constant_worth(w, Constant::Missing, nothing, at);
            lemma_choose_else_one(w, r, test, nothing, whole, at, spoils, Value::Missing, own);
        }
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

/// What the term of a column is worth: [`held`], up to a list of one.
pub(super) closed spec fn column_of(
    e: Env,
    one: bool,
    pattern: Text,
    groups: Seq<Named>,
    k: int,
    v: Value,
) -> Value {
    if spoiled(e, pattern, groups, v) {
        Value::Missing
    } else {
        full_of(e, one, pattern, groups[k], v)
    }
}

/// The groups before `n` with a type, but the one of the column where it tests itself.
spec fn tested(from: Seq<int>, groups: Seq<Named>, one: bool, k: int, n: int) -> bool {
    &&& forall|j: int|
        0 <= j < from.len() ==> 0 <= #[trigger] from[j] < n && groups[from[j]].to is Some
    &&& forall|i: int|
        0 <= i < n && (#[trigger] groups[i]).to is Some && !(one && i == k) ==> from.contains(i)
}

/// With the next group tested too, those up to it are.
proof fn lemma_tested(from: Seq<int>, groups: Seq<Named>, one: bool, k: int, n: int)
    requires
        tested(from, groups, one, k, n),
        0 <= n < groups.len(),
        groups[n].to is Some,
    ensures
        tested(from.push(n), groups, one, k, n + 1),
{
    let all = from.push(n);
    assert(all[from.len() as int] == n);
    assert forall|i: int|
        0 <= i < n + 1 && (#[trigger] groups[i]).to is Some && !(one && i
            == k) implies all.contains(i) by {
        if i < n {
            let j = choose|j: int| 0 <= j < from.len() && from[j] == i;
            assert(all[j] == i);
        }
    }
}

/// Whether a test tells that a group has a text that is no number of its type.
spec fn tests_group(test: Predicate, of: Term, one: bool, pattern: Text, group: Named) -> bool {
    forall|w: World, at: Scope, v: Value, p: means::Predicate|
        #![trigger worth(w, of, at, v), says(test.formal(), p)]
        admits(w.module, w.env) && (one ==> !(v is List)) && worth(w, of, at, v) && says(
            test.formal(),
            p,
        ) ==> tells(w, p, at, fails(w.env, pattern, group, v))
}

/// Whether one of these groups has a text that is no number of its type.
spec fn by_others(e: Env, pattern: Text, groups: Seq<Named>, from: Seq<int>, v: Value) -> bool {
    exists|j: int| 0 <= j < from.len() && fails(e, pattern, groups[#[trigger] from[j]], v)
}

/// The groups that are tested spoil a row where any does, or the column has nothing of its own.
proof fn lemma_spoiled(
    e: Env,
    one: bool,
    pattern: Text,
    groups: Seq<Named>,
    k: int,
    v: Value,
    from: Seq<int>,
)
    requires
        answers_numbers(e),
        one ==> !(v is List),
        0 <= k < groups.len(),
        tested(from, groups, one, k, groups.len() as int),
    ensures
        column_of(e, one, pattern, groups, k, v) == if by_others(e, pattern, groups, from, v) {
            Value::Missing
        } else {
            full_of(e, one, pattern, groups[k], v)
        },
{
    hide(fails);
    hide(full_of);
    lemma_full(e, one, pattern, groups[k], v);
    if by_others(e, pattern, groups, from, v) {
        let j = choose|j: int|
            0 <= j < from.len() && fails(e, pattern, groups[#[trigger] from[j]], v);
        assert(fails(e, pattern, groups[from[j]], v));
    } else if spoiled(e, pattern, groups, v) {
        let i = choose|i: int| 0 <= i < groups.len() && fails(e, pattern, #[trigger] groups[i], v);
        assert(groups[i].to is Some) by {
            reveal(fails);
        }
        if from.contains(i) {
            assert(fails(e, pattern, groups[from[from.index_of(i)]], v));
        } else {
            assert(one && i == k);
        }
    }
}

/// The tests of the groups tell together whether one spoils the row.
#[verifier::spinoff_prover]
proof fn lemma_any_fails(
    w: World,
    p: means::Predicate,
    tests: Seq<Predicate>,
    of: Term,
    one: bool,
    pattern: Text,
    groups: Seq<Named>,
    from: Seq<int>,
    at: Scope,
    v: Value,
)
    requires
        admits(w.module, w.env),
        one ==> !(v is List),
        worth(w, of, at, v),
        tests.len() == from.len(),
        p matches means::Predicate::Any(ps) && crate::made::each_says(tests, ps),
        forall|j: int|
            0 <= j < from.len() ==> #[trigger] tests_group(
                tests[j],
                of,
                one,
                pattern,
                groups[from[j]],
            ),
    ensures
        tells(w, p, at, by_others(w.env, pattern, groups, from, v)),
{
    hide(fails);
    let ps = p->Any_0;
    let hold = Seq::new(from.len(), |j: int| fails(w.env, pattern, groups[from[j]], v));
    assert forall|j: int| 0 <= j < ps.len() implies tells(w, #[trigger] ps[j], at, hold[j]) by {
        assert(tests_group(tests[j], of, one, pattern, groups[from[j]]));
        assert(says(tests[j].formal(), ps[j]));
    }
    lemma_any_tells(w, ps, at, hold);
    assert((exists|j: int| 0 <= j < hold.len() && hold[j]) == by_others(
        w.env,
        pattern,
        groups,
        from,
        v,
    )) by {
        if by_others(w.env, pattern, groups, from, v) {
            let j = choose|j: int|
                0 <= j < from.len() && fails(w.env, pattern, groups[#[trigger] from[j]], v);
            assert(hold[j]);
        } else if exists|j: int| 0 <= j < hold.len() && hold[j] {
            let j = choose|j: int| 0 <= j < hold.len() && hold[j];
            assert(fails(w.env, pattern, groups[from[j]], v));
        }
    }
}

/// The term of a column is worth what [`held`] says, and no list of several where the value is
/// one.
pub(super) proof fn lemma_column_held(
    e: Env,
    single: bool,
    pattern: Text,
    groups: Seq<Named>,
    k: int,
    v: Value,
)
    requires
        answers_numbers(e),
        single ==> !(v is List),
        0 <= k < groups.len(),
    ensures
        one(column_of(e, single, pattern, groups, k, v)) == held(e, pattern, groups, k, v),
        super::columns_proof::flat(column_of(e, single, pattern, groups, k, v)),
        single ==> !(held(e, pattern, groups, k, v) is List),
{
    lemma_full(e, single, pattern, groups[k], v);
    lemma_made_of(e, single, pattern, groups[k], v);
    let ms = makes(e, pattern, groups[k], v);
    let all = made_of(e, single, pattern, groups[k], v);
    lemma_taken(pattern, groups[k].inner, v);
    if single && ms.len() > 0 {
        lemma_few(e, pattern, groups[k], v);
        assert(one(Value::List(ms)) == one(ms[0]));
        assert(one(ms[0]) == ms[0]);
    }
    if all is List {
        assert(within(all) == all->List_0);
    }
}

/// What the column of a group has is no list of lists.
pub(super) proof fn lemma_held_flat(e: Env, pattern: Text, groups: Seq<Named>, k: int, v: Value)
    requires
        answers_numbers(e),
        0 <= k < groups.len(),
    ensures
        super::columns_proof::flat(held(e, pattern, groups, k, v)),
        one(held(e, pattern, groups, k, v)) == held(e, pattern, groups, k, v),
{
    lemma_made_of(e, false, pattern, groups[k], v);
    let ms = makes(e, pattern, groups[k], v);
    if ms.len() == 1 {
        assert(one(Value::List(ms)) == one(ms[0]));
        assert(one(ms[0]) == ms[0]);
    }
}

/// Of a value that is no list a group makes one value at most.
proof fn lemma_few(e: Env, pattern: Text, of: Named, v: Value)
    requires
        !(v is List),
    ensures
        makes(e, pattern, of, v).len() <= 1,
{
    lemma_found(true, pattern, of.inner, v);
    let ts = texts(pattern, of.inner, v);
    assert(ts.len() <= 1);
    ts.map_values(|x: Value| made(e, of.to, x)).lemma_filter_len(|x: Value| !(x is Missing));
}

} // verus!
