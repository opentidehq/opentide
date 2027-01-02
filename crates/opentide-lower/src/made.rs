//! What the JSON that [`crate::form`] writes is read as: the words in which its
//! constructors say what they make, so that the proof of a language's lowering
//! speaks of predicates, terms and plans, and never of JSON.
//!
//! `says` is read the one way that a proof needs: *if* the formal definition
//! reads what was written as `p`, then `p` is what the constructor's name says,
//! of what its parts are read as. That it is read as something is for
//! [`crate::seal`], which gives out no draft that is not.
//!
//! Only ghost code: a normal build has none of it. A proof that needs the names
//! of keys told apart takes them letter by letter (`letters!`).
#[cfg(verus_keep_ghost)]
use opentide_mir::{Json, Kind, is_form, json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, exactly, only, predicate_form, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    As, Case, Clock, Depends, Dialect, Elements, KeepTies, ListKey, MissingKey, OnFailure,
    PastKeep, Quantor, Repeats, Span, Wildcards, Word, WordPart,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::From as Who;
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Op, Predicate, Term, Unknown, Value};

mod dressed;
#[cfg(verus_keep_ghost)]
pub mod nodes;
#[cfg(verus_keep_ghost)]
pub use dressed::{
    dressed, lemma_dress, lemma_dressed, lemma_dressed_plainly, lemma_dressed_plan,
    lemma_dressed_term, lemma_marked, lemma_one_form, lemma_one_form_plan,
};

verus! {

/// Whether a value is read as a predicate, by the readers of some depth.
#[verifier::opaque]
pub open spec fn says(j: formal::Json, p: means::Predicate) -> bool {
    exists|deep: nat| (#[trigger] readers(deep).predicate)(j) == Some(p)
}

/// Whether a value is read as a term, in the same way.
#[verifier::opaque]
pub open spec fn says_term(j: formal::Json, x: means::Term) -> bool {
    exists|deep: nat| (#[trigger] readers(deep).term)(j) == Some(x)
}

/// Whether a value is read as a function with its options.
#[verifier::opaque]
pub open spec fn says_function(j: formal::Json, f: means::Function) -> bool {
    exists|deep: nat| #[trigger] form::function_form(readers(deep), j) == Some(f)
}

/// Whether a value is read as a plan.
#[verifier::opaque]
pub open spec fn says_plan(j: formal::Json, p: means::Plan) -> bool {
    exists|deep: nat| (#[trigger] readers(deep).plan)(j) == Some(p)
}

/// Whether a value is read as some plan.
pub open spec fn says_some(j: formal::Json) -> bool {
    exists|p: means::Plan| #[trigger] says_plan(j, p)
}

/// An object with one member.
pub open spec fn one(key: Seq<char>, v: formal::Json) -> formal::Json {
    formal::Json::Object(seq![(key, v)])
}

/// What is under its name, and under any other.
pub proof fn lemma_one(key: Seq<char>, v: formal::Json)
    ensures
        get(one(key, v), key) == Some(v),
        forall|k: Seq<char>| k != key ==> #[trigger] get(one(key, v), k) is None,
{
    reveal_with_fuel(member, 3);
    let of = seq![(key, v)];
    assert(of.drop_last() =~= Seq::empty());
}

/// What reads a value as a predicate reads its parts one level less deep.
pub proof fn lemma_read(j: formal::Json, p: means::Predicate) -> (deep: nat)
    requires
        says(j, p),
    ensures
        predicate_form(readers(deep), j) == Some(p),
{
    reveal(says);
    reveal(form::readers);
    let n = choose|deep: nat| (#[trigger] readers(deep).predicate)(j) == Some(p);
    (n - 1) as nat
}

/// The same for a term.
pub proof fn lemma_read_term(j: formal::Json, x: means::Term) -> (deep: nat)
    requires
        says_term(j, x),
    ensures
        form::term_form(readers(deep), j) == Some(x),
{
    reveal(says_term);
    reveal(form::readers);
    let n = choose|deep: nat| (#[trigger] readers(deep).term)(j) == Some(x);
    (n - 1) as nat
}

/// The same for a plan.
pub proof fn lemma_read_plan(j: formal::Json, p: means::Plan) -> (deep: nat)
    requires
        says_plan(j, p),
    ensures
        form::plan_form(readers(deep), j) == Some(p),
{
    reveal(says_plan);
    reveal(form::readers);
    let n = choose|deep: nat| (#[trigger] readers(deep).plan)(j) == Some(p);
    (n - 1) as nat
}

/// `all` of some parts says all of what they say.
pub proof fn lemma_all(of: Seq<formal::Json>, p: means::Predicate)
    requires
        says(one("all"@, formal::Json::List(of)), p),
    ensures
        p matches means::Predicate::All(ps) && ps.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> says(#[trigger] of[i], ps[i]),
{
    let j = one("all"@, formal::Json::List(of));
    let deep = lemma_read(j, p);
    lemma_one("all"@, formal::Json::List(of));
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// `any` of some parts says any of what they say.
pub proof fn lemma_any(of: Seq<formal::Json>, p: means::Predicate)
    requires
        says(one("any"@, formal::Json::List(of)), p),
    ensures
        p matches means::Predicate::Any(ps) && ps.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> says(#[trigger] of[i], ps[i]),
{
    letters!["all" "any"];
    let j = one("any"@, formal::Json::List(of));
    let deep = lemma_read(j, p);
    lemma_one("any"@, formal::Json::List(of));
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// `not` says not what its part says.
pub proof fn lemma_not(of: formal::Json, p: means::Predicate)
    requires
        says(one("not"@, of), p),
    ensures
        p matches means::Predicate::Not(q) && says(of, *q),
{
    letters!["all" "any" "not"];
    let deep = lemma_read(one("not"@, of), p);
    lemma_one("not"@, of);
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// `settle` settles what its part says.
pub proof fn lemma_settle(of: formal::Json, p: means::Predicate)
    requires
        says(one("settle"@, of), p),
    ensures
        p matches means::Predicate::Settle(q) && says(of, *q),
{
    letters!["all" "any" "not" "settle"];
    let deep = lemma_read(one("settle"@, of), p);
    lemma_one("settle"@, of);
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// The values of some parts.
pub open spec fn each<T: Value>(of: Seq<T>) -> formal::Json {
    formal::Json::List(of.map_values(|v: T| v.formal()))
}

/// Whether each part is read as its predicate.
pub open spec fn each_says(of: Seq<Predicate>, ps: Seq<means::Predicate>) -> bool {
    &&& ps.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> says((#[trigger] of[i]).formal(), ps[i])
}

/// A name that no member has is under nothing.
pub proof fn lemma_absent(of: Seq<(Seq<char>, formal::Json)>)
    ensures
        forall|k: Seq<char>|
            (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != k) ==> #[trigger] member(
                of,
                k,
            ) is None,
{
    assert forall|k: Seq<char>|
        (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != k) implies #[trigger] member(
        of,
        k,
    ) is None by {
        lemma_under(of, k, -1);
    }
}

/// The last member with a name is what is under it.
pub proof fn lemma_there(of: Seq<(Seq<char>, formal::Json)>, i: int)
    requires
        0 <= i < of.len(),
        forall|n: int| i < n < of.len() ==> (#[trigger] of[n]).0 != of[i].0,
    ensures
        member(of, of[i].0) == Some(of[i].1),
{
    lemma_under(of, of[i].0, i);
}

/// `lit` is the truth it says.
pub proof fn lemma_literal(of: Truth, p: means::Predicate)
    requires
        says(one("lit"@, of.formal()), p),
    ensures
        p == means::Predicate::Lit(of),
{
    letters!["all" "any" "not" "settle" "lit"];
    let deep = lemma_read(one("lit"@, of.formal()), p);
    lemma_one("lit"@, of.formal());
    reveal(form::predicate_form);
    let j = of.formal();
    assert(of.word() == formal::value_of(j));
    assert forall|a: Truth| #[trigger] a.word() == of.word() implies a == of by {}
}

/// `present` asks it of what it says, and an empty list is none.
pub proof fn lemma_present(of: formal::Json, p: means::Predicate)
    requires
        says(one("present"@, of), p),
    ensures
        p matches means::Predicate::Present(x, empty) && says_term(of, x) && empty
            == means::Choice::Set(false),
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list"];
    let deep = lemma_read(one("present"@, of), p);
    lemma_one("present"@, of);
    reveal(form::predicate_form);
    reveal(says_term);
}

/// The same of one that says by whom it was written and where.
pub proof fn lemma_present_in(j: formal::Json, of: formal::Json, p: means::Predicate)
    requires
        j is Object,
        forall|k: Seq<char>| !put_later(k) ==> #[trigger] get(j, k) == get(one("present"@, of), k),
        says(j, p),
    ensures
        p matches means::Predicate::Present(x, empty) && says_term(of, x) && empty
            == means::Choice::Set(false),
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list" "match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written"];
    let deep = lemma_read(j, p);
    lemma_one("present"@, of);
    reveal(form::predicate_form);
    reveal(says_term);
}

/// `truth` is the value of what it says.
pub proof fn lemma_truth(of: formal::Json, p: means::Predicate)
    requires
        says(one("truth"@, of), p),
    ensures
        p matches means::Predicate::Truth(x) && says_term(of, x),
{
    letters!["all" "any" "not" "settle" "lit" "present" "truth"];
    let deep = lemma_read(one("truth"@, of), p);
    lemma_one("truth"@, of);
    reveal(form::predicate_form);
    reveal(says_term);
}

/// `some` asks it of the elements of what it says.
pub proof fn lemma_some(of: formal::Json, name: Seq<char>, meets: formal::Json, p: means::Predicate)
    requires
        says(
            formal::Json::Object(
                seq![("some"@, of), ("as"@, formal::Json::Str(name)), ("where"@, meets)],
            ),
            p,
        ),
    ensures
        p matches means::Predicate::Some(x, element, q) && says_term(of, x) && element == name
            && says(meets, *q),
{
    letters!["all" "any" "not" "settle" "lit" "present" "truth" "some" "as" "where"];
    let written = seq![("some"@, of), ("as"@, formal::Json::Str(name)), ("where"@, meets)];
    let deep = lemma_read(formal::Json::Object(written), p);
    lemma_absent(written);
    lemma_there(written, 0);
    lemma_there(written, 1);
    lemma_there(written, 2);
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// `every` asks it of the elements of what it says.
pub proof fn lemma_every(
    of: formal::Json,
    name: Seq<char>,
    meets: formal::Json,
    p: means::Predicate,
)
    requires
        says(
            formal::Json::Object(
                seq![("every"@, of), ("as"@, formal::Json::Str(name)), ("where"@, meets)],
            ),
            p,
        ),
    ensures
        p matches means::Predicate::Every(x, element, q) && says_term(of, x) && element == name
            && says(meets, *q),
{
    letters!["all" "any" "not" "settle" "lit" "present" "truth" "some" "every" "as" "where"];
    let written = seq![("every"@, of), ("as"@, formal::Json::Str(name)), ("where"@, meets)];
    let deep = lemma_read(formal::Json::Object(written), p);
    lemma_absent(written);
    lemma_there(written, 0);
    lemma_there(written, 1);
    lemma_there(written, 2);
    reveal(form::predicate_form);
    reveal(says);
    reveal(says_term);
}

/// Whether an open predicate has this name, and is one of these two.
pub open spec fn opens(
    of: means::Open<means::Predicate>,
    why: Unknown,
    a: formal::Json,
    b: formal::Json,
) -> bool {
    &&& of.id == why.name()
    &&& of.candidates matches Some(ps) && ps.len() == 2 && says(a, ps[0]) && says(b, ps[1])
}

/// An open predicate is one of the two it says, under its name.
pub proof fn lemma_open(why: Unknown, a: formal::Json, b: formal::Json, p: means::Predicate)
    requires
        says(open_json(why, formal::Json::List(seq![a, b])), p),
    ensures
        p matches means::Predicate::Open(of) && opens(of, why, a, b),
{
    letters!["all" "any" "not" "settle" "lit" "present" "truth" "some" "every" "test" "open" "id" "reason"];
    let list = formal::Json::List(seq![a, b]);
    let j = open_json(why, list);
    let deep = lemma_read(j, p);
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
    reveal(form::predicate_form);
    reveal(says);
    assert(list->List_0[0] == a && list->List_0[1] == b);
}

/// The members a list of keys and values makes.
pub open spec fn written(of: Seq<(&str, Json)>) -> Seq<(Seq<char>, formal::Json)> {
    of.map_values(|m: (&str, Json)| (m.0@, json(m.1)))
}

/// Whether a value is a test: of this term, by this operator with its options,
/// with these values, and giving that when it is undecided. It says nothing
/// more.
pub open spec fn compares(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
) -> bool {
    j == formal::Json::Object(
        seq![("test"@, of), ("op"@, formal::Json::Str(op.name())), ("values"@, values)] + op.says()
            + seq![("missing"@, missing)],
    )
}

} // verus!

verus! {

/// A list of values.
pub open spec fn listed(of: Seq<Json>) -> formal::Json {
    formal::Json::List(of.map_values(|j: Json| json(j)))
}

/// Members in the formal definition.
pub open spec fn members_of(of: Seq<(String, Json)>) -> Seq<(Seq<char>, formal::Json)> {
    of.map_values(|m: (String, Json)| (m.0@, json(m.1)))
}

/// An object of members.
pub open spec fn with_members(of: Seq<(&str, Json)>) -> formal::Json {
    formal::Json::Object(written(of))
}

/// What the last of some members with a name is, at `i`; -1 for none.
pub proof fn lemma_under(of: Seq<(Seq<char>, formal::Json)>, key: Seq<char>, i: int)
    requires
        -1 <= i < of.len(),
        i >= 0 ==> of[i].0 == key,
        forall|k: int| i < k < of.len() ==> (#[trigger] of[k]).0 != key,
    ensures
        member(of, key) == if i < 0 {
            None
        } else {
            Some(of[i].1)
        },
    decreases of.len(),
{
    if of.len() > 0 && i < of.len() - 1 {
        assert(of.last() == of[of.len() - 1]);
        lemma_under(of.drop_last(), key, i);
    }
}

/// Whether an object is another with a value under a key.
pub open spec fn put_in(
    of: formal::Json,
    key: Seq<char>,
    v: formal::Json,
    r: formal::Json,
) -> bool {
    if of is Object {
        &&& r is Object
        &&& get(r, key) == Some(v)
        &&& forall|k: Seq<char>| k != key ==> #[trigger] get(r, k) == get(of, k)
        &&& forall|keys: Seq<Seq<char>>| #[trigger] exactly(r, keys) ==> exactly(of, keys)
    } else {
        r == of
    }
}

/// Members that are others but for the name of one, or one more at the end.
proof fn lemma_beside(
    of: Seq<(Seq<char>, formal::Json)>,
    r: Seq<(Seq<char>, formal::Json)>,
    key: Seq<char>,
    i: int,
    k: Seq<char>,
)
    requires
        0 <= i < r.len(),
        r[i].0 == key,
        k != key,
        r.len() == of.len() && of[i].0 == key || r.len() == of.len() + 1 && i == of.len(),
        forall|n: int| 0 <= n < r.len() && n != i ==> #[trigger] r[n] == of[n],
    ensures
        member(r, k) == member(of, k),
    decreases r.len(),
{
    if i == r.len() - 1 {
        if r.len() == of.len() {
            assert(r.drop_last() =~= of.drop_last());
        } else {
            assert(r.drop_last() =~= of);
        }
    } else {
        lemma_beside(of.drop_last(), r.drop_last(), key, i, k);
    }
}

/// What [`put_in`] says holds where the last member of a name is written over,
/// or one put after all.
pub proof fn lemma_put(of: Seq<(String, Json)>, r: Seq<(String, Json)>, key: Seq<char>, i: int)
    requires
        0 <= i < r.len(),
        r[i].0@ == key,
        r.len() == of.len() && of[i].0@ == key || r.len() == of.len() + 1 && i == of.len(),
        forall|n: int| 0 <= n < r.len() && n != i ==> #[trigger] r[n] == of[n],
        forall|n: int| i < n < r.len() ==> (#[trigger] r[n]).0@ != key,
    ensures
        put_in(
            formal::Json::Object(members_of(of)),
            key,
            json(r[i].1),
            formal::Json::Object(members_of(r)),
        ),
{
    let (a, b) = (members_of(of), members_of(r));
    lemma_under(b, key, i);
    assert forall|k: Seq<char>| k != key implies member(b, k) == member(a, k) by {
        lemma_beside(a, b, key, i, k);
    }
    assert forall|keys: Seq<Seq<char>>| #[trigger]
        exactly(formal::Json::Object(b), keys) implies exactly(formal::Json::Object(a), keys) by {
        reveal(form::exactly);
        assert forall|n: int| 0 <= n < a.len() implies keys.contains((#[trigger] a[n]).0) by {
            assert(b[n].0 == a[n].0);
        }
    }
}

/// Lists and objects are those of their values and members.
pub proof fn lemma_json(j: Json)
    ensures
        j.kind matches Kind::List(of) ==> json(j) == listed(of@),
        j.kind matches Kind::Object(of) ==> json(j) == formal::Json::Object(members_of(of@)),
{
    match j.kind {
        Kind::List(of) => {
            assert(json(j)->List_0 =~= listed(of@)->List_0);
        },
        Kind::Object(of) => {
            assert(json(j)->Object_0 =~= members_of(of@));
        },
        _ => {},
    }
}

/// A value nobody states, as [`form::open_form`](opentide_semantics::form::open_form) reads it.
pub open spec fn open_json(why: Unknown, of: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            ("open"@, of),
            ("id"@, formal::Json::Str(why.name())),
            ("reason"@, formal::Json::Str(why.because())),
        ],
    )
}

} // verus!

/// What a term of these members is read as: the names that tell the kinds of
/// term apart, and what the reader gives.
macro_rules! term_reads {
    ($($(#[$doc:meta])* $lemma:ident($($arg:ident: $ty:ty),*) [$($key:literal ($($value:tt)*)),+]
        [$($name:literal)*] |$x:ident| { $($means:tt)* };)+) => { verus! { $(
        $(#[$doc])*
        pub proof fn $lemma($($arg: $ty,)* $x: means::Term)
            requires
                says_term(formal::Json::Object(seq![$(($key@, $($value)*)),+]), $x),
            ensures
                $($means)*,
        {
            letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
                "box" "open" "held" $($name)*];
            let of = seq![$(($key@, $($value)*)),+];
            let deep = lemma_read_term(formal::Json::Object(of), $x);
            lemma_absent(of);
            if of.len() > 0 { lemma_there(of, 0); }
            if of.len() > 1 { lemma_there(of, 1); }
            if of.len() > 2 { lemma_there(of, 2); }
            reveal(form::term_form);
            reveal(form::constant);
            reveal(says);
            reveal(says_term);
            reveal(says_plan);
            reveal(says_function);
            assert(form::function_form(readers(deep), formal::Json::Object(of)) is Some ==>
                says_function(formal::Json::Object(of), form::function_form(readers(deep), formal::Json::Object(of))->0));
        }
    )+ } };
}

term_reads! {
    /// A column is read by its name.
    lemma_field(name: Seq<char>) ["field" (formal::Json::Str(name))] ["of"]
        |x| { x == means::Term::Field(name, None) };
    /// One of another side by both names.
    lemma_field_of(name: Seq<char>, side: Seq<char>)
        ["field" (formal::Json::Str(name)), "of" (formal::Json::Str(side))] []
        |x| { x == means::Term::Field(name, Some(side)) };
    /// A column as the row has it is read by its name.
    lemma_held(name: Seq<char>) ["held" (formal::Json::Str(name))] ["of"]
        |x| { x == means::Term::Held(name, None) };
    /// One of another side by both names.
    lemma_held_of(name: Seq<char>, side: Seq<char>)
        ["held" (formal::Json::Str(name)), "of" (formal::Json::Str(side))] []
        |x| { x == means::Term::Held(name, Some(side)) };
    /// A constant without a type is the value its JSON is.
    lemma_constant(of: formal::Json) ["const" (of)] ["type"]
        |x| { x == means::Term::Const(formal::value_of(of)) };
    /// A call is of its arguments.
    lemma_call(name: Seq<char>, args: formal::Json)
        ["call" (formal::Json::Str(name)), "args" (args)] ["lists"]
        |x| { (x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && says_function(call_json(name, args), f)) };
    /// A constant with its type.
    lemma_typed(of: formal::Json, kind: Seq<char>)
        ["const" (of), "type" (formal::Json::Str(kind))] []
        |x| { (x matches means::Term::Const(v) && constant_says((of, Some(kind)), v)) };
    /// The first of some cases.
    lemma_choose(of: Seq<(Predicate, Term)>) ["choose" (each_case(of))] ["else"]
        |x| { (x matches means::Term::Choose(ps, None) && cases_say(of, ps)) };
    /// And what it is where none is.
    lemma_choose_else(of: Seq<(Predicate, Term)>, other: formal::Json)
        ["choose" (each_case(of)), "else" (other)] []
        |x| { (x matches means::Term::Choose(ps, Some(o)) && cases_say(of, ps) && says_term(other, *o)) };
    /// A predicate as a value.
    lemma_bool(of: formal::Json) ["bool" (of)] []
        |x| { (x matches means::Term::Bool(p) && says(of, *p)) };
    /// The element of a list.
    lemma_element(name: Seq<char>) ["element" (formal::Json::Str(name))] []
        |x| { x == means::Term::Element(name) };
    /// A value passed in.
    lemma_param(name: Seq<char>) ["param" (formal::Json::Str(name))] []
        |x| { x == means::Term::Param(name) };
    /// The whole row.
    lemma_row() ["row" (formal::Json::Str("values"@))] ["values" "columns"]
        |x| { x == means::Term::Row };
    /// Each column of the row.
    lemma_columns() ["row" (formal::Json::Str("columns"@))] ["values" "columns"]
        |x| { x == means::Term::Columns };
    /// The run's time.
    lemma_now() ["run" (formal::Json::Str("now"@))] ["now" "start" "end"]
        |x| { x == means::Term::Now };
    /// The start of its window.
    lemma_start() ["run" (formal::Json::Str("start"@))] ["now" "start" "end"]
        |x| { x == means::Term::Start };
    /// The end of its window.
    lemma_end() ["run" (formal::Json::Str("end"@))] ["now" "start" "end"]
        |x| { x == means::Term::End };
    /// That of a plan that is passed values.
    lemma_scalar_params(plan: formal::Json, column: Seq<char>, passed: formal::Json)
        ["scalar" (plan), "column" (formal::Json::Str(column)), "params" (passed)] []
        |x| { (x matches means::Term::Scalar(p, c, params) && says_plan(plan, *p) && c == column
            && nodes::pairs_say(passed, params)) };
    /// The column of a plan's one row.
    lemma_scalar(plan: formal::Json, column: Seq<char>)
        ["scalar" (plan), "column" (formal::Json::Str(column))] ["params"]
        |x| { (x matches means::Term::Scalar(p, c, params) && says_plan(plan, *p) && c == column
            && params.len() == 0) };
}

verus! {

/// An open term as an object: what it is one of, and why nobody states which.
pub open spec fn open_object(of: formal::Json, why: Unknown) -> formal::Json {
    formal::Json::Object(
        seq![
            ("open"@, of),
            ("id"@, formal::Json::Str(why.name())),
            ("reason"@, formal::Json::Str(why.because())),
        ],
    )
}

/// An open term is read as one: it has no key of another kind of term. Both
/// lemmas below share this, so that the chain of kinds is walked once, with no
/// reader but that of terms revealed.
pub(crate) proof fn lemma_open_read(
    r: form::Readers,
    of: formal::Json,
    why: Unknown,
    x: means::Term,
)
    requires
        form::term_form(r, open_object(of, why)) == Some(x),
    ensures
        form::open_form(open_object(of, why), r.term) matches Some(open) && x == means::Term::Open(
            open,
        ),
        get(open_object(of, why), "open"@) == Some(of),
        get(open_object(of, why), "id"@) == Some(formal::Json::Str(why.name())),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
        "box" "open" "id" "reason"];
    let members = open_object(of, why)->Object_0;
    lemma_absent(members);
    lemma_there(members, 0);
    lemma_there(members, 1);
    reveal(form::term_form);
}

/// One of two terms.
pub proof fn lemma_open_term(why: Unknown, a: formal::Json, b: formal::Json, x: means::Term)
    requires
        says_term(open_object(formal::Json::List(seq![a, b]), why), x),
    ensures
        x matches means::Term::Open(of) && term_opens(of, why, a, b),
{
    let both = seq![a, b];
    let of = formal::Json::List(both);
    let deep = lemma_read_term(open_object(of, why), x);
    lemma_open_read(readers(deep), of, why, x);
    reveal(says_term);
    assert(both[0] == a && both[1] == b);
}

/// Any value at all.
pub proof fn lemma_any_term(why: Unknown, x: means::Term)
    requires
        says_term(open_object(formal::Json::Str("any"@), why), x),
    ensures
        x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None,
{
    let of = formal::Json::Str("any"@);
    let deep = lemma_read_term(open_object(of, why), x);
    lemma_open_read(readers(deep), of, why, x);
}

/// Whether a list is read as these terms.
pub open spec fn terms_say(of: formal::Json, xs: Seq<means::Term>) -> bool {
    of matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> says_term(#[trigger] all[i], xs[i])
}

} // verus!

verus! {

/// An object that has a name has it among those it may have.
proof fn lemma_known(j: formal::Json, name: Seq<char>, keys: Seq<Seq<char>>)
    requires
        get(j, name) is Some,
        exactly(j, keys),
    ensures
        keys.contains(name),
{
    reveal(form::exactly);
    let of = j->Object_0;
    if forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != name {
        lemma_under(of, name, -1);
    }
}

/// The names that may be put in a test after it is made.
pub open spec fn put_later(name: Seq<char>) -> bool {
    name == "match"@ || name == "as"@ || name == "elements"@ || name == "negated"@ || name
        == "both_missing"@ || name == "from"@ || name == "at"@ || name == "via"@ || name
        == "written"@
}

/// An option whose every word is read as itself.
#[cfg(verus_keep_ghost)]
pub trait Reads: Word + Value {
    /// The option that a word is written as is that word.
    proof fn lemma_reads(self)
        ensures
            form::option::<Self>(self.formal()) == Some(means::Choice::Set(self)),
    ;
}

/// Whether an operator is read as another, with its options.
pub open spec fn op_says(op: Op, o: means::Op) -> bool {
    match op {
        Op::Eq(_) => o is Eq,
        Op::Lt => o is Lt,
        Op::Le => o is Le,
        Op::Gt => o is Gt,
        Op::Ge => o is Ge,
        Op::Prefix(_) => o is Prefix,
        Op::Suffix(_) => o is Suffix,
        Op::Contains(_) => o is Contains,
        Op::Glob(_, wildcards) => o matches means::Op::Glob(w) && form::option::<Wildcards>(
            wildcards.formal(),
        ) == Some(w),
        Op::Regex(_, dialect, flags, span) => o matches means::Op::Regex(d, f, s) && form::option::<
            Dialect,
        >(dialect.formal()) == Some(d) && f == flags@ && form::option::<Span>(span.formal())
            == Some(s),
        Op::Word(_, tokenizer, part) => o matches means::Op::Word(t, w) && form::name_option(
            tokenizer.formal(),
        ) == Some(t) && form::option::<WordPart>(part.formal()) == Some(w),
        Op::Cidr => o is Cidr,
    }
}

/// How the letter case of an operator is read: exact where it says none.
pub open spec fn case_says(op: Op, case: means::Choice<Case>) -> bool {
    match op {
        Op::Eq(Some(of))
        | Op::Prefix(of)
        | Op::Suffix(of)
        | Op::Contains(of)
        | Op::Glob(of, _)
        | Op::Regex(of, _, _, _)
        | Op::Word(of, _, _) => form::option::<Case>(of.formal()) == Some(case),
        _ => case == means::Choice::Set(Case::Exact),
    }
}

/// What a test has under each name, from how it was made.
proof fn lemma_compares(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
)
    requires
        compares(j, of, op, values, missing),
    ensures
        get(j, "test"@) == Some(of),
        get(j, "op"@) == Some(formal::Json::Str(op.name())),
        get(j, "values"@) == Some(values),
        get(j, "missing"@) == Some(missing),
        forall|k: Seq<char>|
            k != "test"@ && k != "op"@ && k != "values"@ && k != "missing"@ ==> #[trigger] get(j, k)
                == member(op.says(), k),
{
    letters!["test" "op" "values" "missing" "case" "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    let all = j->Object_0;
    let own = op.says();
    let n = all.len();
    assert(n == own.len() + 4);
    assert forall|i: int| 0 <= i < own.len() implies #[trigger] all[i + 3] == own[i] by {}
    assert forall|i: int| 0 <= i < own.len() implies (#[trigger] own[i]).0 != "test"@ && own[i].0
        != "op"@ && own[i].0 != "values"@ && own[i].0 != "missing"@ by {}
    assert forall|i: int| 3 <= i < n - 1 implies (#[trigger] all[i]) == own[i - 3] by {}
    lemma_there(all, n - 1);
    lemma_there(all, 2);
    lemma_there(all, 1);
    lemma_there(all, 0);
    assert forall|k: Seq<char>|
        k != "test"@ && k != "op"@ && k != "values"@ && k != "missing"@ implies #[trigger] get(j, k)
        == member(own, k) by {
        lemma_inner(all, own, 3, k);
    }
}

/// Members around others whose names are not asked for.
proof fn lemma_inner(
    all: Seq<(Seq<char>, formal::Json)>,
    own: Seq<(Seq<char>, formal::Json)>,
    before: nat,
    k: Seq<char>,
)
    requires
        all.len() >= before + own.len(),
        forall|i: int| 0 <= i < own.len() ==> #[trigger] all[i + before] == own[i],
        forall|i: int|
            0 <= i < all.len() && (i < before || i >= before + own.len()) ==> (#[trigger] all[i]).0
                != k,
    ensures
        member(all, k) == member(own, k),
    decreases all.len(),
{
    if all.len() == 0 {
    } else if all.len() > before + own.len() {
        lemma_inner(all.drop_last(), own, before, k);
    } else if own.len() > 0 {
        assert(all.last() == own.last()) by {
            assert(all[own.len() - 1 + before] == own[own.len() - 1]);
        }
        if own.last().0 != k {
            lemma_inner(all.drop_last(), own.drop_last(), before, k);
        }
    } else {
        lemma_inner(all.drop_last(), own, (before - 1) as nat, k);
    }
}

/// What a test is read as: `first` is how it was made, and `j` what became of
/// it.
pub proof fn lemma_test(
    first: formal::Json,
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
    p: means::Predicate,
)
    requires
        compares(first, of, op, values, missing),
        forall|k: Seq<char>| !put_later(k) ==> #[trigger] get(j, k) == get(first, k),
        says(j, p),
    ensures
        p is Test,
        says_term(of, p->Test_0.test),
        terms_say(values, p->Test_0.values),
        op_says(op, p->Test_0.op),
        case_says(op, p->Test_0.case),
        form::option::<Truth>(missing) == Some(p->Test_0.missing),
        form::unless(
            j,
            "match"@,
            |v: formal::Json| form::option::<Quantor>(v),
            means::Choice::Set(Quantor::Any),
        ) == Some(p->Test_0.matches),
        form::maybe(j, "as"@, |v: formal::Json| form::option::<As>(v)) == Some(p->Test_0.convert),
        form::unless(
            j,
            "elements"@,
            |v: formal::Json| form::option::<Elements>(v),
            means::Choice::Set(Elements::Any),
        ) == Some(p->Test_0.elements),
        form::unless(
            j,
            "negated"@,
            |v: formal::Json| form::option::<bool>(v),
            means::Choice::Set(false),
        ) == Some(p->Test_0.negated),
        match get(j, "both_missing"@) {
            Some(both) => form::option::<Truth>(both) == Some(p->Test_0.both_missing),
            None => p->Test_0.both_missing == p->Test_0.missing,
        },
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list" "truth" "some" "every" "test" "op"
        "values" "match" "case" "elements" "negated" "missing" "both_missing" "dialect" "flags" "span"
        "wildcards" "tokenizer" "part" "as" "from" "where" "at" "via" "written"];
    let deep = lemma_read(j, p);
    let r = readers(deep);
    lemma_compares(first, of, op, values, missing);
    lemma_test_is(j, r);
    lemma_op(j, op);
    reveal(form::test_form);
    reveal(says_term);
}

/// The same where a letter case is put in it too.
pub proof fn lemma_test_cased(
    first: formal::Json,
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
    case: formal::Json,
    p: means::Predicate,
)
    requires
        compares(first, of, op, values, missing),
        forall|k: Seq<char>|
            !put_later(k) && k != "case"@ ==> #[trigger] get(j, k) == get(first, k),
        get(j, "case"@) == Some(case),
        says(j, p),
    ensures
        p is Test,
        says_term(of, p->Test_0.test),
        terms_say(values, p->Test_0.values),
        op_says(op, p->Test_0.op),
        form::option::<Case>(case) == Some(p->Test_0.case),
        form::option::<Truth>(missing) == Some(p->Test_0.missing),
        form::unless(
            j,
            "match"@,
            |v: formal::Json| form::option::<Quantor>(v),
            means::Choice::Set(Quantor::Any),
        ) == Some(p->Test_0.matches),
        form::maybe(j, "as"@, |v: formal::Json| form::option::<As>(v)) == Some(p->Test_0.convert),
        form::unless(
            j,
            "elements"@,
            |v: formal::Json| form::option::<Elements>(v),
            means::Choice::Set(Elements::Any),
        ) == Some(p->Test_0.elements),
        form::unless(
            j,
            "negated"@,
            |v: formal::Json| form::option::<bool>(v),
            means::Choice::Set(false),
        ) == Some(p->Test_0.negated),
        match get(j, "both_missing"@) {
            Some(both) => form::option::<Truth>(both) == Some(p->Test_0.both_missing),
            None => p->Test_0.both_missing == p->Test_0.missing,
        },
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list" "truth" "some" "every" "test" "op"
        "values" "match" "case" "elements" "negated" "missing" "both_missing" "dialect" "flags" "span"
        "wildcards" "tokenizer" "part" "as" "from" "where" "at" "via" "written"];
    let deep = lemma_read(j, p);
    let r = readers(deep);
    lemma_compares(first, of, op, values, missing);
    lemma_test_is(j, r);
    lemma_op(j, op);
    reveal(form::test_form);
    reveal(says_term);
}

/// A test to which nothing was added has the defaults: one of the values, and
/// one of the elements of a list, with no conversion.
pub proof fn lemma_usual(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
    p: means::Predicate,
)
    requires
        compares(j, of, op, values, missing),
        says(j, p),
    ensures
        p is Test,
        says_term(of, p->Test_0.test),
        terms_say(values, p->Test_0.values),
        op_says(op, p->Test_0.op),
        case_says(op, p->Test_0.case),
        form::option::<Truth>(missing) == Some(p->Test_0.missing),
        p->Test_0.both_missing == p->Test_0.missing,
        p->Test_0.matches == means::Choice::Set(Quantor::Any),
        p->Test_0.elements == means::Choice::Set(Elements::Any),
        p->Test_0.negated == means::Choice::Set(false),
        p->Test_0.convert is None,
{
    letters!["match" "as" "elements" "negated" "both_missing" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    lemma_test(j, j, of, op, values, missing, p);
    lemma_compares(j, of, op, values, missing);
    lemma_own_options(op, "match"@);
    lemma_own_options(op, "as"@);
    lemma_own_options(op, "elements"@);
    lemma_own_options(op, "negated"@);
    lemma_own_options(op, "both_missing"@);
}

/// What is not said of a test is not in it.
pub proof fn lemma_plain_options(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    missing: formal::Json,
)
    requires
        compares(j, of, op, values, missing),
    ensures
        get(j, "match"@) is None,
        get(j, "as"@) is None,
        get(j, "elements"@) is None,
        get(j, "negated"@) is None,
        get(j, "both_missing"@) is None,
        get(j, "from"@) is None,
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    lemma_compares(j, of, op, values, missing);
    lemma_own_options(op, "match"@);
    lemma_own_options(op, "as"@);
    lemma_own_options(op, "elements"@);
    lemma_own_options(op, "negated"@);
    lemma_own_options(op, "both_missing"@);
    lemma_own_options(op, "from"@);
}

/// An operator has no options but its own.
proof fn lemma_own_options(op: Op, k: Seq<char>)
    requires
        k != "case"@ && k != "wildcards"@ && k != "dialect"@ && k != "flags"@ && k != "span"@ && k
            != "tokenizer"@ && k != "part"@,
    ensures
        member(op.says(), k) is None,
{
    reveal_with_fuel(member, 6);
}

/// What has `test` is a test.
proof fn lemma_test_is(j: formal::Json, r: form::Readers)
    requires
        get(j, "test"@) is Some,
        predicate_form(r, j) is Some,
    ensures
        form::test_form(r, j) is Some,
        predicate_form(r, j) == Some(means::Predicate::Test(form::test_form(r, j)->0)),
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list" "truth" "some" "every" "test"
        "as" "where" "at" "via" "written"];
    let mark = seq!["at"@, "via"@, "written"@];
    let kinds = seq![
        seq!["all"@] + mark,
        seq!["any"@] + mark,
        seq!["not"@] + mark,
        seq!["settle"@] + mark,
        seq!["lit"@] + mark,
        seq!["present"@, "empty_list"@] + mark,
        seq!["truth"@] + mark,
        seq!["some"@, "where"@, "as"@] + mark,
        seq!["every"@, "where"@, "as"@] + mark,
    ];
    assert forall|i: int| 0 <= i < kinds.len() implies !exactly(j, #[trigger] kinds[i]) by {
        if exactly(j, kinds[i]) {
            lemma_known(j, "test"@, kinds[i]);
        }
    }
    assert(!exactly(j, kinds[0]) && !exactly(j, kinds[1]) && !exactly(j, kinds[2]) && !exactly(
        j,
        kinds[3],
    ) && !exactly(j, kinds[4]) && !exactly(j, kinds[5]) && !exactly(j, kinds[6]) && !exactly(
        j,
        kinds[7],
    ) && !exactly(j, kinds[8]));
    reveal(form::only);
    reveal(form::predicate_form);
}

/// How a test's operator is read.
proof fn lemma_op(j: formal::Json, op: Op)
    requires
        get(j, "op"@) == Some(formal::Json::Str(op.name())),
        forall|k: Seq<char>|
            !put_later(k) && k != "test"@ && k != "op"@ && k != "values"@ && k != "missing"@ && k
                != "case"@ ==> #[trigger] get(j, k) == member(op.says(), k),
    ensures
        form::op_form(j) matches Some(o) ==> op_says(op, o),
        get(j, "case"@) == member(op.says(), "case"@) ==> (form::unless(
            j,
            "case"@,
            |v: formal::Json| form::option::<Case>(v),
            means::Choice::Set(Case::Exact),
        ) matches Some(case) ==> case_says(op, case)),
{
    letters!["test" "op" "values" "match" "case" "elements" "negated" "missing" "both_missing" "dialect" "flags" "span"
        "wildcards" "tokenizer" "part" "as" "from" "at" "via" "written"
        "eq" "lt" "le" "gt" "ge" "prefix" "suffix" "contains" "glob" "regex" "word" "cidr"];
    let own = op.says();
    lemma_absent(own);
    if own.len() > 0 {
        lemma_there(own, 0);
    }
    if own.len() > 1 {
        lemma_there(own, 1);
    }
    if own.len() > 2 {
        lemma_there(own, 2);
    }
    if own.len() > 3 {
        lemma_there(own, 3);
    }
    reveal(form::op_form);
    if let Op::Regex(_, _, flags, _) = op {
        assert(flags@.len() == 0 ==> flags@ =~= Seq::empty());
        assert(own[0].0 == "case"@ && own[1].0 == "dialect"@);
        assert(get(j, "dialect"@) is Some && get(j, "span"@) is Some);
        assert(flags@.len() == 0 ==> get(j, "flags"@) is None);
    }
}

} // verus!

verus! {

/// A call without options.
pub open spec fn call_json(name: Seq<char>, args: formal::Json) -> formal::Json {
    formal::Json::Object(seq![("call"@, formal::Json::Str(name)), ("args"@, args)])
}

/// Whether a constant written so is this value.
pub open spec fn constant_says(of: (formal::Json, Option<Seq<char>>), v: Means) -> bool {
    match of.1 {
        None => v == formal::value_of(of.0),
        Some(kind) => form::constant(
            formal::Json::Object(seq![("const"@, of.0), ("type"@, formal::Json::Str(kind))]),
        ) == Some(v),
    }
}

/// A name with a term.
pub open spec fn pair(of: (String, Term)) -> formal::Json {
    formal::Json::List(seq![formal::Json::Str(of.0@), of.1.formal()])
}

/// Names with terms.
pub open spec fn each_pair(of: Seq<(String, Term)>) -> formal::Json {
    formal::Json::List(of.map_values(|one: (String, Term)| pair(one)))
}

/// A case of `choose`.
pub open spec fn case(of: (Predicate, Term)) -> formal::Json {
    formal::Json::List(seq![of.0.formal(), of.1.formal()])
}

/// Its cases.
pub open spec fn each_case(of: Seq<(Predicate, Term)>) -> formal::Json {
    formal::Json::List(of.map_values(|one: (Predicate, Term)| case(one)))
}

/// Whether each case is read as one of these.
pub open spec fn cases_say(
    of: Seq<(Predicate, Term)>,
    ps: Seq<(means::Predicate, means::Term)>,
) -> bool {
    &&& of.len() == ps.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> says((#[trigger] of[i]).0.formal(), ps[i].0) && says_term(
            of[i].1.formal(),
            ps[i].1,
        )
}

/// An open predicate is one of all it says, under its name.
pub proof fn lemma_open_all(why: Unknown, of: Seq<formal::Json>, p: means::Predicate)
    requires
        says(open_json(why, formal::Json::List(of)), p),
    ensures
        p matches means::Predicate::Open(open) && open.id == why.name() && (
        open.candidates matches Some(ps) && ps.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> says(#[trigger] of[i], ps[i])),
{
    letters!["all" "any" "not" "settle" "lit" "present" "truth" "some" "every" "test" "open" "id" "reason"];
    let j = open_json(why, formal::Json::List(of));
    let deep = lemma_read(j, p);
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
    reveal(form::predicate_form);
    reveal(says);
}

/// An option that is one of some words, by the name of why it is open.
pub open spec fn several<T>(why: Unknown, of: Seq<T>) -> means::Choice<T> {
    means::Choice::Open(means::Open { id: why.name(), candidates: Some(of) })
}

/// An option of several words is read as these.
pub proof fn lemma_several<T: Reads>(why: Unknown, of: Seq<T>, c: means::Choice<T>)
    requires
        form::option::<T>(open_json(why, each(of))) == Some(c),
    ensures
        c == several(why, of),
{
    letters!["any" "open" "id" "reason" "example"];
    let j = open_json(why, each(of));
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
    let parts = each(of)->List_0;
    let read = |v: formal::Json| form::word_of::<T>(v);
    let open = c->Open_0;
    let all = open.candidates->0;
    assert(all == parts.map_values(|v: formal::Json| read(v)->0));
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] all[i] == of[i] by {
        assert(parts[i] == of[i].formal());
        of[i].lemma_reads();
    }
    assert(all =~= of);
}

/// Whether an open term has this name, and is one of these two.
pub open spec fn term_opens(
    of: means::Open<means::Term>,
    why: Unknown,
    a: formal::Json,
    b: formal::Json,
) -> bool {
    &&& of.id == why.name()
    &&& of.candidates matches Some(xs) && xs.len() == 2 && says_term(a, xs[0]) && says_term(
        b,
        xs[1],
    )
}

/// An argument of a box.
pub open spec fn argument(of: Argument) -> formal::Json {
    match of {
        Argument::Row => formal::Json::Object(seq![("row"@, formal::Json::Bool(true))]),
        Argument::Of(x) => x.formal(),
        Argument::Named(name, x) => pair((name, x)),
    }
}

/// Its arguments.
pub open spec fn each_argument(of: Seq<Argument>) -> formal::Json {
    formal::Json::List(of.map_values(|one: Argument| argument(one)))
}

/// Whether a value has the shape of a term, which no other argument of a box
/// has. Every constructor of one gives it, and a place keeps it; a term that a
/// profile's JSON writes has to show it.
pub open spec fn plainly(j: formal::Json) -> bool {
    j is Object && get(j, "row"@) != Some(formal::Json::Bool(true))
}

/// The names a term is written with, but for the row's.
pub open spec fn of_terms(k: Seq<char>) -> bool {
    k == "field"@ || k == "of"@ || k == "const"@ || k == "type"@ || k == "call"@ || k == "args"@
        || k == "choose"@ || k == "else"@ || k == "bool"@ || k == "scalar"@ || k == "column"@ || k
        == "run"@ || k == "param"@ || k == "element"@ || k == "open"@ || k == "id"@ || k
        == "reason"@ || k == "box"@ || k == "why"@ || k == "reads"@ || k == "same_answer"@ || k
        == "on_failure"@
}

/// What is written with these names has the shape of a term.
pub proof fn lemma_plainly(j: formal::Json)
    requires
        j is Object,
        forall|i: int|
            0 <= i < j->Object_0.len() ==> of_terms((#[trigger] j->Object_0[i]).0)
                || j->Object_0[i].1 is Str,
    ensures
        plainly(j),
{
    letters!["row" "field" "of" "const" "type" "call" "args" "choose" "else" "bool" "scalar" "column"
        "run" "param" "element" "open" "id" "reason" "box" "why" "reads" "same_answer" "on_failure"];
    if get(j, "row"@) == Some(formal::Json::Bool(true)) {
        lemma_known_as(j->Object_0, "row"@);
    }
}

/// What is under a name is a member with that name.
pub proof fn lemma_known_as(of: Seq<(Seq<char>, formal::Json)>, k: Seq<char>)
    requires
        member(of, k) is Some,
    ensures
        exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == (k, member(of, k)->0),
    decreases of.len(),
{
    if of.last().0 != k {
        lemma_known_as(of.drop_last(), k);
        let i = choose|i: int|
            0 <= i < of.len() - 1 && #[trigger] of.drop_last()[i] == (k, member(of, k)->0);
        assert(of[i] == (k, member(of, k)->0));
    } else {
        assert(of[of.len() - 1] == (k, member(of, k)->0));
    }
}

/// Whether an argument is read as this one.
pub open spec fn argument_says(of: Argument, x: means::Argument) -> bool {
    match of {
        Argument::Row => x is Row,
        Argument::Of(a) => plainly(a.formal()) ==> (x matches means::Argument::Term(None, t)
            && says_term(a.formal(), t)),
        Argument::Named(n, a) => x matches means::Argument::Term(Some(name), t) && n@ == name
            && says_term(a.formal(), t),
    }
}

/// Whether each argument is read as one of these.
pub open spec fn arguments_say(of: Seq<Argument>, xs: Seq<means::Argument>) -> bool {
    &&& of.len() == xs.len()
    &&& forall|i: int| 0 <= i < of.len() ==> argument_says(#[trigger] of[i], xs[i])
}

/// Whether a box is read as this call.
pub open spec fn box_says(of: Boxed, call: means::Opaque) -> bool {
    &&& call.name == of.name@
    &&& arguments_say(of.args@, call.args)
    &&& call.reads == match of.reads {
        Some(reads) => reads,
        None => Depends::Outside,
    }
    &&& call.repeats == match of.same_answer {
        Some(same) => same,
        None => Repeats::Never,
    }
    &&& call.on_failure == of.on_failure
    &&& call.holds is None
}

/// The names a box is written with.
pub open spec fn box_name(name: Seq<char>) -> bool {
    name == "box"@ || name == "args"@ || name == "why"@ || name == "reads"@ || name
        == "same_answer"@ || name == "on_failure"@
}

/// A box is written with no other name.
proof fn lemma_box_names(of: Boxed)
    ensures
        forall|i: int| 0 <= i < of.says().len() ==> box_name((#[trigger] of.says()[i]).0),
{
}

/// A box has no key of another kind of term, so it is read by the call it is.
proof fn lemma_box_read(of: Boxed, r: form::Readers, x: means::Term)
    requires
        form::term_form(r, formal::Json::Object(of.says())) == Some(x),
    ensures
        form::opaque(r, formal::Json::Object(of.says())) matches Some(call) && x
            == means::Term::Opaque(call),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
        "box" "args" "why" "reads" "same_answer" "on_failure"];
    let all = of.says();
    lemma_box_names(of);
    lemma_absent(all);
    lemma_there(all, 0);
    reveal(form::term_form);
}

/// A box is read as the call it was made of.
pub proof fn lemma_boxed(of: Boxed, x: means::Term)
    requires
        says_term(formal::Json::Object(of.says()), x),
    ensures
        x matches means::Term::Opaque(call) && box_says(of, call),
{
    let j = formal::Json::Object(of.says());
    let deep = lemma_read_term(j, x);
    lemma_box_read(of, readers(deep), x);
    lemma_called(of, readers(deep), form::opaque(readers(deep), j)->0);
}

/// What is under each name a box may have, in the object it is written as.
proof fn lemma_box_members(of: Boxed)
    ensures
        member(of.says(), "box"@) == Some(formal::Json::Str(of.name@)),
        member(of.says(), "args"@) == Some(each_argument(of.args@)),
        member(of.says(), "why"@) == Some(of.why.formal()),
        member(of.says(), "reads"@) == match of.reads {
            Some(reads) => Some(reads.formal()),
            None => None,
        },
        member(of.says(), "same_answer"@) == match of.same_answer {
            Some(same) => Some(same.formal()),
            None => None,
        },
        member(of.says(), "on_failure"@) == match of.on_failure {
            Some(failure) => Some(failure.formal()),
            None => None,
        },
        member(of.says(), "holds"@) is None,
{
    letters!["box" "args" "why" "reads" "same_answer" "on_failure" "holds"];
    let all = of.says();
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    if all.len() > 3 {
        lemma_there(all, 3);
    }
    if all.len() > 4 {
        lemma_there(all, 4);
    }
    if all.len() > 5 {
        lemma_there(all, 5);
    }
}

/// No two words of a box's options are written alike.
proof fn lemma_box_words()
    ensures
        forall|a: Depends, b: Depends| #[trigger] a.word() == #[trigger] b.word() ==> a == b,
        forall|a: Repeats, b: Repeats| #[trigger] a.word() == #[trigger] b.word() ==> a == b,
        forall|a: OnFailure, b: OnFailure| #[trigger] a.word() == #[trigger] b.word() ==> a == b,
{
    letters!["group" "args" "table" "outside" "always" "never" "missing" "drop" "fail"];
}

/// So is the call by itself, of a term and of a plan.
pub proof fn lemma_called(of: Boxed, r: form::Readers, call: means::Opaque)
    requires
        form::opaque(r, formal::Json::Object(of.says())) == Some(call),
        exists|deep: nat| r == readers(deep),
    ensures
        box_says(of, call),
{
    lemma_box_members(of);
    lemma_box_words();
    reveal(form::opaque);
    let args = each_argument(of.args@);
    assert(form::arguments(r, args) == Some(call.args));
    assert forall|i: int| 0 <= i < of.args@.len() implies argument_says(
        #[trigger] of.args@[i],
        call.args[i],
    ) by {
        assert(args->List_0[i] == argument(of.args@[i]));
        lemma_argument(r, of.args@[i], call.args[i]);
    }
}

/// An argument is read as what it is made of.
proof fn lemma_argument(r: form::Readers, of: Argument, x: means::Argument)
    requires
        form::argument(r, argument(of)) == Some(x),
        exists|deep: nat| r == readers(deep),
    ensures
        argument_says(of, x),
{
    letters!["row" "values" "field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "box"];
    reveal(says_term);
    let row = seq![("row"@, formal::Json::Bool(true))];
    lemma_there(row, 0);
    match of {
        Argument::Named(name, a) => {
            let both = argument(of)->List_0;
            assert(both[0] == formal::Json::Str(name@) && both[1] == a.formal());
        },
        _ => {},
    }
}

} // verus!

verus! {

/// A node with its members.
pub open spec fn node_json(name: Seq<char>, of: Seq<(Seq<char>, formal::Json)>) -> formal::Json {
    formal::Json::Object(seq![("node"@, formal::Json::Str(name))] + of)
}

/// A source is read as its names, by an event's time, over the run's window.
pub proof fn lemma_source(names: Seq<String>, of: formal::Json, p: means::Plan)
    requires
        says_plan(node_json("source"@, seq![("name"@, of)]), p),
        of == if names.len() == 1 {
            formal::Json::Str(names[0]@)
        } else {
            each(names)
        },
    ensures
        p matches means::Plan::Source { names: all, clock, window } && all == names.map_values(
            |n: String| n@,
        ) && clock == means::Choice::Set(Clock::Time) && window is Run,
{
    letters!["node" "name" "clock" "window" "source"];
    let j = node_json("source"@, seq![("name"@, of)]);
    let deep = lemma_read_plan(j, p);
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    reveal(form::plan_form);
    reveal(form::source_form);
    let all = p->Source_names;
    if names.len() != 1 {
        assert forall|i: int| 0 <= i < names.len() implies #[trigger] all[i] == names[i]@ by {
            assert(of->List_0[i] == formal::Json::Str(names[i]@));
        }
    }
    assert(all =~= names.map_values(|n: String| n@));
}

/// A filter is of its input, by its predicate.
pub proof fn lemma_filter(input: formal::Json, meets: formal::Json, p: means::Plan)
    requires
        says_plan(node_json("filter"@, seq![("input"@, input), ("where"@, meets)]), p),
    ensures
        p matches means::Plan::Filter { input: q, condition } && says_plan(input, *q) && says(
            meets,
            condition,
        ),
{
    letters!["node" "input" "where" "from" "source" "reference" "alerts" "values" "ref" "filter"];
    let j = node_json("filter"@, seq![("input"@, input), ("where"@, meets)]);
    let deep = lemma_read_plan(j, p);
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
    reveal(form::plan_form);
    reveal(form::filter_form);
    reveal(says);
    reveal(says_plan);
}

/// The same of a filter that says the rule asks for it.
pub proof fn lemma_filter_by_rule(
    input: formal::Json,
    meets: formal::Json,
    from: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(
            node_json("filter"@, seq![("input"@, input), ("where"@, meets), ("from"@, from)]),
            p,
        ),
    ensures
        p matches means::Plan::Filter { input: q, condition } && says_plan(input, *q) && says(
            meets,
            condition,
        ),
{
    letters!["node" "input" "where" "from" "source" "reference" "alerts" "values" "ref" "filter"];
    let j = node_json("filter"@, seq![("input"@, input), ("where"@, meets), ("from"@, from)]);
    let deep = lemma_read_plan(j, p);
    lemma_absent(j->Object_0);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
    lemma_there(j->Object_0, 3);
    reveal(form::plan_form);
    reveal(form::filter_form);
    reveal(says);
    reveal(says_plan);
}

} // verus!

verus! {

/// A filter that says who wrote it is read as a filter still.
pub proof fn lemma_filter_from(
    j: formal::Json,
    input: formal::Json,
    meets: formal::Json,
    who: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        nodes::is_node(j, "filter"@, seq![("input"@, input), ("where"@, meets), ("from"@, who)]),
    ensures
        p matches means::Plan::Filter { input: q, condition } && says_plan(input, *q) && says(
            meets,
            condition,
        ),
{
    letters!["node" "input" "where" "from" "filter"];
    let all = seq![
        ("node"@, formal::Json::Str("filter"@)),
        ("input"@, input),
        ("where"@, meets),
        ("from"@, who),
    ];
    assert(all =~= seq![("node"@, formal::Json::Str("filter"@))] + seq![
        ("input"@, input),
        ("where"@, meets),
        ("from"@, who),
    ]);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "where"@) == member(all, "where"@));
    nodes::lemma_filter_says(j, p);
}

/// A `keep` with no `per` and no order, of a count that something states, is read
/// as the first rows of all, in an order that nothing gives: what a limit of a
/// whole result is.
pub proof fn lemma_keep_first(
    j: formal::Json,
    input: formal::Json,
    n: u32,
    who: Who,
    past: PastKeep,
    ties: KeepTies,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        nodes::is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, nodes::by_whom(formal::Json::Int(n as int), who)),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, formal::Json::List(Seq::empty())),
                ("past"@, past.formal()),
                ("ties"@, ties.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n: count, per, order, ties: t, past: s }
            && says_plan(input, *q) && count == means::Choice::Set(n as nat) && per.terms.len() == 0
            && order == means::Choice::Set(Seq::<means::OrderKey>::empty()) && t
            == means::Choice::Set(ties) && s == means::Choice::Set(past),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep" "missing_key" "list_key" "open"];
    let of = seq![
        ("input"@, input),
        ("n"@, nodes::by_whom(formal::Json::Int(n as int), who)),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, formal::Json::List(Seq::empty())),
        ("past"@, past.formal()),
        ("ties"@, ties.formal()),
    ];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_there(all, 6);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    nodes::lemma_keep_says(j, p);
    let count = p->Keep_n;
    nodes::lemma_count(n, count);
    nodes::lemma_set::<PastKeep>(past, p->Keep_past);
    nodes::lemma_set::<KeepTies>(ties, p->Keep_ties);
    // An empty list is an order of no keys.
    let order = p->Keep_order;
    let empty = formal::Json::List(Seq::empty());
    reveal(nodes::says_order);
    let deep = choose|deep: nat| #[trigger] form::order(readers(deep), empty) == Some(order);
    reveal(form::order);
    assert(!has_key(empty, "open"@));
    assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// The first row of each key that some terms are, where a row without one stands alone.
pub proof fn lemma_keep_one(j: formal::Json, input: formal::Json, per: Seq<Term>, p: means::Plan)
    requires
        says_plan(j, p),
        nodes::is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 1u32.formal()),
                ("per"@, each(per)),
                ("missing_key"@, MissingKey::Alone.formal()),
                ("order"@, formal::Json::List(Seq::empty())),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n, per: by, order, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(1nat) && terms_say(each(per), by.terms) && by.list
            == means::Choice::Set(ListKey::Whole) && by.missing == Some(
            means::Choice::Set(MissingKey::Alone),
        ) && order == means::Choice::Set(Seq::<means::OrderKey>::empty()) && ties
            == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep" "missing_key" "list_key" "open"];
    let of = seq![
        ("input"@, input),
        ("n"@, 1u32.formal()),
        ("per"@, each(per)),
        ("missing_key"@, MissingKey::Alone.formal()),
        ("order"@, formal::Json::List(Seq::empty())),
    ];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    nodes::lemma_keep_says(j, p);
    nodes::lemma_count(1, p->Keep_n);
    let by = p->Keep_per;
    nodes::lemma_set::<MissingKey>(MissingKey::Alone, by.missing->0);
    let order = p->Keep_order;
    let empty = formal::Json::List(Seq::empty());
    reveal(nodes::says_order);
    let deep = choose|deep: nat| #[trigger] form::order(readers(deep), empty) == Some(order);
    reveal(form::order);
    assert(!has_key(empty, "open"@));
    assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// Whether a module has just these plans, each read from what is written
/// under its name.
pub open spec fn module_says(m: means::Module, plans: Seq<(Seq<char>, formal::Json)>) -> bool {
    &&& forall|name: Seq<char>| #[trigger]
        m.plans.dom().contains(name) <==> member(plans, name) is Some
    &&& forall|name: Seq<char>| #[trigger]
        m.plans.dom().contains(name) ==> says_plan(member(plans, name)->0, m.plans[name])
}

/// A module is read plan by plan from its form.
pub proof fn lemma_module(j: formal::Json, plans: Seq<(Seq<char>, formal::Json)>, m: means::Module)
    requires
        is_form(j, m),
        get(j, "plans"@) == Some(formal::Json::Object(plans)),
    ensures
        module_says(m, plans),
{
    reveal(is_form);
    reveal(form::module_of);
    reveal(says_plan);
    let r = readers(form::depth(j));
    let of = formal::Json::Object(plans);
    let keys = plans.map_values(|m: (Seq<char>, formal::Json)| m.0);
    assert forall|name: Seq<char>| #[trigger]
        m.plans.dom().contains(name) <==> member(plans, name) is Some by {
        if keys.contains(name) {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == name;
            if member(plans, name) is None {
                lemma_missed(plans, name, i);
            }
        }
        if member(plans, name) is Some {
            lemma_known_as(plans, name);
            let i = choose|i: int|
                0 <= i < plans.len() && #[trigger] plans[i] == (name, member(plans, name)->0);
            assert(keys[i] == name);
        }
    }
    assert forall|name: Seq<char>| #[trigger] m.plans.dom().contains(name) implies says_plan(
        member(plans, name)->0,
        m.plans[name],
    ) by {
        lemma_known_as(plans, name);
        let i = choose|i: int|
            0 <= i < plans.len() && #[trigger] plans[i] == (name, member(plans, name)->0);
        assert((r.plan)(plans[i].1) is Some);
    }
}

/// Of plans whose names differ, a module that has just them reads every one.
pub proof fn lemma_each_read(m: means::Module, plans: Seq<(Seq<char>, formal::Json)>)
    requires
        module_says(m, plans),
        forall|i: int, j: int|
            0 <= i < j < plans.len() ==> (#[trigger] plans[i]).0 != (#[trigger] plans[j]).0,
    ensures
        forall|i: int| 0 <= i < plans.len() ==> says_some((#[trigger] plans[i]).1),
{
    assert forall|i: int| 0 <= i < plans.len() implies says_some((#[trigger] plans[i]).1) by {
        let name = plans[i].0;
        lemma_under(plans, name, i);
        assert(m.plans.dom().contains(name));
        assert(says_plan(plans[i].1, m.plans[name]));
    }
}

/// A name some member has is under something.
proof fn lemma_missed(of: Seq<(Seq<char>, formal::Json)>, k: Seq<char>, i: int)
    requires
        0 <= i < of.len(),
        of[i].0 == k,
    ensures
        member(of, k) is Some,
    decreases of.len(),
{
    if of.last().0 != k {
        lemma_missed(of.drop_last(), k, i);
    }
}

} // verus!

verus! {

/// The words that some names stand for, the last of a name counting: what a
/// module calls its tokenizers.
pub open spec fn cuts_of(of: Seq<(String, String)>) -> Map<Seq<char>, Seq<char>>
    decreases of.len(),
{
    if of.len() == 0 {
        Map::empty()
    } else {
        cuts_of(of.drop_last()).insert(of.last().0@, of.last().1@)
    }
}

/// The members of the object that a module writes them as.
pub open spec fn cut_members(of: Seq<(String, String)>) -> Seq<(Seq<char>, formal::Json)> {
    of.map_values(|m: (String, String)| (m.0@, formal::Json::Str(m.1@)))
}

/// A name is one of them exactly when one of the pairs has it.
pub proof fn lemma_cuts_names(of: Seq<(String, String)>, name: Seq<char>)
    ensures
        cuts_of(of).contains_key(name) <==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0@ == name,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_cuts_names(rest, name);
        if cuts_of(rest).contains_key(name) {
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0@ == name;
            assert(of[i] == rest[i]);
        }
        if of.last().0@ == name {
            assert(of[of.len() - 1].0@ == name);
        }
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == name {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == name;
            if i < rest.len() {
                assert(rest[i] == of[i]);
            }
        }
    }
}

/// What is under a name of the object is the pattern that the name stands for.
proof fn lemma_cut_member(of: Seq<(String, String)>, name: Seq<char>)
    ensures
        cuts_of(of).contains_key(name) <==> member(cut_members(of), name) is Some,
        cuts_of(of).contains_key(name) ==> member(cut_members(of), name) == Some(
            formal::Json::Str(cuts_of(of)[name]),
        ),
    decreases of.len(),
{
    if of.len() > 0 {
        assert(cut_members(of).drop_last() =~= cut_members(of.drop_last()));
        lemma_cut_member(of.drop_last(), name);
    }
}

/// A module has the tokenizers that its form writes.
pub proof fn lemma_module_cuts(j: formal::Json, of: Seq<(String, String)>, m: means::Module)
    requires
        is_form(j, m),
        get(j, "tokenizers"@) == if of.len() == 0 {
            None::<formal::Json>
        } else {
            Some(formal::Json::Object(cut_members(of)))
        },
    ensures
        m.tokenizers == cuts_of(of),
{
    reveal(is_form);
    reveal(form::module_of);
    if of.len() > 0 {
        let all = cut_members(of);
        let keys = all.map_values(|m: (Seq<char>, formal::Json)| m.0);
        assert forall|name: Seq<char>| #[trigger]
            m.tokenizers.dom().contains(name) <==> cuts_of(of).contains_key(name) by {
            lemma_cut_member(of, name);
            if keys.contains(name) {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == name;
                if member(all, name) is None {
                    lemma_missed(all, name, i);
                }
            }
            if member(all, name) is Some {
                lemma_known_as(all, name);
                let i = choose|i: int|
                    0 <= i < all.len() && #[trigger] all[i] == (name, member(all, name)->0);
                assert(keys[i] == name);
            }
        }
        assert forall|name: Seq<char>| #[trigger]
            m.tokenizers.dom().contains(name) implies m.tokenizers[name] == cuts_of(of)[name] by {
            lemma_cut_member(of, name);
            lemma_known_as(all, name);
            let i = choose|i: int|
                0 <= i < all.len() && #[trigger] all[i] == (name, member(all, name)->0);
            assert(form::a_name(all[i].1) is Some);
        }
        assert(m.tokenizers =~= cuts_of(of));
    }
}

/// A module evaluates once the plans that its form names.
pub proof fn lemma_module_once(j: formal::Json, of: Seq<String>, m: means::Module)
    requires
        is_form(j, m),
        get(j, "once"@) == if of.len() == 0 {
            None::<formal::Json>
        } else {
            Some(each(of))
        },
    ensures
        m.once == of.map_values(|one: String| one@).to_set(),
{
    reveal(is_form);
    reveal(form::module_of);
    let names = of.map_values(|one: String| one@);
    if of.len() == 0 {
        assert(names =~= Seq::empty());
    } else {
        assert(form::names(each(of))->0 =~= names) by {
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] form::a_name(
                each(of)->List_0[i],
            ) == Some(names[i]) by {
                assert(each(of)->List_0[i] == of[i].formal());
            }
        }
    }
}

/// Whether no two of some plans have one name.
pub open spec fn each_its_name(plans: Seq<(Seq<char>, formal::Json)>) -> bool {
    forall|i: int, k: int|
        0 <= i < k < plans.len() ==> (#[trigger] plans[i]).0 != (#[trigger] plans[k]).0
}

/// A form that is read as a module names no member twice, so none of its plans hides
/// another. A draft in which a name was given twice is none, and a lowering need not show
/// that it gives each once.
pub proof fn lemma_module_names(
    j: formal::Json,
    plans: Seq<(Seq<char>, formal::Json)>,
    m: means::Module,
)
    requires
        is_form(j, m),
        get(j, "plans"@) == Some(formal::Json::Object(plans)),
    ensures
        each_its_name(plans),
{
    assert(form::is_plain(j)) by {
        reveal(is_form);
        reveal(form::module_of);
    }
    lemma_form_is_object(j, m);
    let of = j->Object_0;
    lemma_known_as(of, "plans"@);
    let n = choose|n: int|
        0 <= n < of.len() && #[trigger] of[n] == ("plans"@, formal::Json::Object(plans));
    reveal_with_fuel(form::is_plain, 2);
    assert(form::is_plain(of[n].1));
}

/// The form of a module is an object.
pub proof fn lemma_form_is_object(j: formal::Json, m: means::Module)
    requires
        is_form(j, m),
    ensures
        j is Object,
{
    reveal(is_form);
    reveal(form::module_of);
}

/// A module whose form says `null` for its alert level has none.
pub proof fn lemma_module_alert(j: formal::Json, m: means::Module)
    requires
        is_form(j, m),
        get(j, "alert"@) == Some(formal::Json::Null),
    ensures
        m.alert is None,
{
    reveal(is_form);
    reveal(form::module_of);
}

/// A name that none of the first members has is found among those after them.
pub proof fn lemma_after(
    first: Seq<(Seq<char>, formal::Json)>,
    more: Seq<(Seq<char>, formal::Json)>,
    k: Seq<char>,
)
    requires
        forall|i: int| 0 <= i < first.len() ==> (#[trigger] first[i]).0 != k,
    ensures
        member(first + more, k) == member(more, k),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(first + more =~= first);
        lemma_absent(first);
    } else {
        assert((first + more).drop_last() =~= first + more.drop_last());
        lemma_after(first, more.drop_last(), k);
    }
}

} // verus!
