//! Tests with every way a language has to put their comparisons together: one
//! of the values or all of them, one element of a tested list or every one,
//! negated or not, converted first, and what an undecided one gives.
//!
//! What is proved: such a test holds exactly when `passes` says so, which names
//! no connective of three values. A comparison is decided one way, the other,
//! or not at all, and `passes` says of each one which way it has to be. The
//! values it is compared with may be fields, and a field may have several.
//!
//! [`crate::told`] has the usual test, which is one of these.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, over_elements, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_some, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each as each_json, lemma_one, lemma_plain_options, lemma_read,
    lemma_test, one as one_json, op_says, open_json, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, plain, second, tells, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{As, Elements, Quantor, Truth};

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// How the comparisons of a test are put together.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct How {
    /// Whether all of the values have to match, and not one of them.
    pub all: bool,
    /// Whether each element of a tested list has to match, and not one of
    /// them; `None` says neither, which is one of them.
    pub every: Option<bool>,
    /// What both sides are converted to first.
    pub converted: Option<As>,
    /// Whether the operator is written negated.
    pub negated: bool,
    /// What it gives when it is undecided.
    pub missing: Truth,
}

/// A test put together so.
#[verus_spec(r =>
    ensures
        get(r.formal(), "from"@) is None,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> made_so(p, of, op, values@, how),
)]
pub fn tested(of: Term, op: Op, values: Vec<Term>, how: How) -> Predicate {
    let first = Predicate::test(of, op, values, how.missing);
    let mut made = first;
    proof_decl! { let ghost start = first.formal(); }
    if how.all {
        made = made.matching(Quantor::All);
    }
    proof_decl! { let ghost second = made.formal(); }
    if let Some(every) = how.every {
        made = made.elements(if every { Elements::All } else { Elements::Any });
    }
    proof_decl! { let ghost third = made.formal(); }
    if let Some(to) = how.converted {
        made = made.converted(to);
    }
    proof_decl! { let ghost fourth = made.formal(); }
    if how.negated {
        made = made.negated();
    }
    proof! {
        let r = made.formal();
        reveal_strlit("from");
        reveal_strlit("test");
        reveal_strlit("op");
        reveal_strlit("values");
        reveal_strlit("missing");
        reveal_strlit("match");
        reveal_strlit("elements");
        reveal_strlit("as");
        reveal_strlit("negated");
        lemma_unmarked(seq![start, second, third, fourth, r], of, op, values@, how);
        assert forall|p: means::Predicate| #[trigger] says(r, p) implies made_so(p, of, op, values@, how) by {
            lemma_made(seq![start, second, third, fourth, r], of, op, values@, how, p);
        }
    }
    made
}

/// `present`, of which an empty list is a value too.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
            && says_term(of.formal(), x) && empty == means::Choice::Set(true)),
)]
pub fn there_if_empty(of: Term) -> Predicate {
    let first = Predicate::present(of);
    let r = first.with("empty_list", true);
    proof! {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies (p matches means::Predicate::Present(x, empty)
            && says_term(of.formal(), x) && empty == means::Choice::Set(true)) by {
            lemma_if_empty(of.formal(), first.formal(), r.formal(), p);
        }
    }
    r
}

verus! {

/// Whether a predicate is a test of a term against these, put together so.
pub open spec fn made_so(
    p: means::Predicate,
    of: Term,
    op: Op,
    values: Seq<Term>,
    how: How,
) -> bool {
    &&& p matches means::Predicate::Test(p)
    &&& says_term(of.formal(), p.test)
    &&& op_says(op, p.op)
    &&& case_says(op, p.case)
    &&& p.values.len() == values.len()
    &&& forall|i: int|
        0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), p.values[i])
    &&& put_so(p, how)
}

/// Whether a test has just these options.
pub open spec fn put_so(p: means::Test, how: How) -> bool {
    &&& p.matches == means::Choice::Set(
        if how.all {
            Quantor::All
        } else {
            Quantor::Any
        },
    )
    &&& p.elements == means::Choice::Set(
        if how.every == Some(true) {
            Elements::All
        } else {
            Elements::Any
        },
    )
    &&& p.negated == means::Choice::Set(how.negated)
    &&& p.missing == means::Choice::Set(how.missing)
    &&& p.both_missing == means::Choice::Set(how.missing)
    &&& p.convert == match how.converted {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// What an option adds to a test, where it adds any.
pub open spec fn adds(
    of: formal::Json,
    key: Seq<char>,
    v: Option<formal::Json>,
    r: formal::Json,
) -> bool {
    match v {
        Some(v) => put_in(of, key, v, r),
        None => r == of,
    }
}

/// `true` is read as itself.
pub(crate) proof fn lemma_yes()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    let j = formal::Json::Bool(true);
    assert(true.word() == formal::value_of(j));
    assert(!has_key(j, "open"@));
    assert(form::word_of::<bool>(j) == Some(true));
}

/// A test to which these options are added has them, and for the others what a
/// test has that names none.
proof fn lemma_made(
    parts: Seq<formal::Json>,
    of: Term,
    op: Op,
    values: Seq<Term>,
    how: How,
    p: means::Predicate,
)
    requires
        parts.len() == 5,
        compares(parts[0], of.formal(), op, each_json(values), how.missing.formal()),
        adds(
            parts[0],
            "match"@,
            if how.all {
                Some(Quantor::All.formal())
            } else {
                None
            },
            parts[1],
        ),
        adds(
            parts[1],
            "elements"@,
            match how.every {
                Some(true) => Some(Elements::All.formal()),
                Some(false) => Some(Elements::Any.formal()),
                None => None,
            },
            parts[2],
        ),
        adds(
            parts[2],
            "as"@,
            match how.converted {
                Some(to) => Some(to.formal()),
                None => None,
            },
            parts[3],
        ),
        adds(
            parts[3],
            "negated"@,
            if how.negated {
                Some(formal::Json::Bool(true))
            } else {
                None
            },
            parts[4],
        ),
        says(parts[4], p),
    ensures
        made_so(p, of, op, values, how),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    let (first, last, missing) = (parts[0], parts[4], how.missing.formal());
    lemma_plain_options(first, of.formal(), op, each_json(values), missing);
    lemma_test(first, last, of.formal(), op, each_json(values), missing, p);
    how.missing.lemma_reads();
    Quantor::All.lemma_reads();
    Elements::All.lemma_reads();
    Elements::Any.lemma_reads();
    if let Some(to) = how.converted {
        to.lemma_reads();
    }
    lemma_yes();
    let all = each_json(values)->List_0;
    let ps = p->Test_0.values;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        ps[i],
    ) by {
        assert(all[i] == values[i].formal());
    }
}

/// A test that is made with a conversion that is left open, and then negated or
/// not, converts to the candidate that is taken and has the other options of
/// `how`.
pub proof fn lemma_made_open(
    parts: Seq<formal::Json>,
    of: Term,
    op: Op,
    values: Seq<Term>,
    how: How,
    why: Unknown,
    a: As,
    b: As,
    p: means::Predicate,
)
    requires
        parts.len() == 3,
        how.converted is None,
        !how.all,
        how.every is None,
        compares(parts[0], of.formal(), op, each_json(values), how.missing.formal()),
        put_in(
            parts[0],
            "as"@,
            open_json(why, formal::Json::List(seq![a.formal(), b.formal()])),
            parts[1],
        ),
        adds(
            parts[1],
            "negated"@,
            if how.negated {
                Some(formal::Json::Bool(true))
            } else {
                None
            },
            parts[2],
        ),
        says(parts[2], p),
    ensures
        p matches means::Predicate::Test(t) && says_term(of.formal(), t.test) && op_says(op, t.op)
            && case_says(op, t.case) && t.values.len() == values.len() && (forall|i: int|
            0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), t.values[i]))
            && put_so(means::Test { convert: None, ..t }, how) && (forall|e: Env| #[trigger]
            taken_if(e, t.convert) == Some(
                if second(e, why.name()) {
                    b
                } else {
                    a
                },
            )),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part" "open" "id" "reason"];
    let (first, last, missing) = (parts[0], parts[2], how.missing.formal());
    let open = open_json(why, formal::Json::List(seq![a.formal(), b.formal()]));
    lemma_plain_options(first, of.formal(), op, each_json(values), missing);
    lemma_test(first, last, of.formal(), op, each_json(values), missing, p);
    how.missing.lemma_reads();
    lemma_yes();
    assert(get(last, "as"@) == Some(open));
    let t = p->Test_0;
    let c = t.convert->0;
    assert(t.convert is Some);
    lemma_open_option(why, a, b, c);
    let all = each_json(values)->List_0;
    let ps = t.values;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        ps[i],
    ) by {
        assert(all[i] == values[i].formal());
    }
}

/// Two tests that differ only in how their conversion is written, with one taken,
/// say the same.
proof fn lemma_same_test(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    set: means::Test,
    v: Value,
    values: Seq<Value>,
)
    requires
        set == (means::Test { convert: set.convert, ..t }),
        taken_if(e, t.convert) == taken_if(e, set.convert),
    ensures
        test(e, own, t, v, values) == test(e, own, set, v, values),
{
    hide(compare);
    assert forall|x: Value, y: Value| #[trigger]
        compare(e, own, t, x, y) == compare(e, own, set, x, y) by {
        reveal(compare);
    }
    reveal(test);
    let given = compared_with(values, taken(e, t.elements));
    let matching = |p: means::Test|
        |a: Value|
            {
                let each = given.map_values(|b: Value| compare(e, own, p, a, b));
                if taken(e, p.matches) is Any {
                    any(each)
                } else {
                    all(each)
                }
            };
    assert forall|a: Value| #[trigger] matching(t)(a) == matching(set)(a) by {
        assert(given.map_values(|b: Value| compare(e, own, t, a, b)) =~= given.map_values(
            |b: Value| compare(e, own, set, a, b),
        ));
    }
    assert(matching(t) =~= matching(set));
}

/// Such a test tells what one says that names the candidate taken.
pub proof fn lemma_open_tells(
    w: World,
    t: means::Test,
    how: How,
    to: As,
    at: Scope,
    v: Value,
    u: Value,
)
    requires
        how.converted == Some(to),
        put_so(means::Test { convert: None, ..t }, How { converted: None, ..how }),
        taken_if(w.env, t.convert) == Some(to),
        gives(w, t.test, at, v),
        t.values.len() == 1,
        gives(w, t.values[0], at, u),
    ensures
        tells(
            w,
            means::Predicate::Test(t),
            at,
            passes(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), how, v, seq![u]),
        ),
{
    let (e, own) = (w.env, w.module.tokenizers);
    let values = seq![u];
    let set = means::Test { convert: Some(means::Choice::Set(to)), ..t };
    let holds = passes(e, own, t.op, taken(e, t.case), how, v, values);
    assert(put_so(set, how));
    lemma_passes(e, own, set, how, v, values);
    lemma_same_test(e, own, t, set, v, values);
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Test(t);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(s)
        && (s is True <==> holds)) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) is Ok);
        if let Ok(all) = each(1, f) {
            assert(f(0) == Ok::<Value, Stop>(all[0]));
            assert(all =~= values);
        }
    }
}

/// A test that is made so does not say who wrote it.
proof fn lemma_unmarked(parts: Seq<formal::Json>, of: Term, op: Op, values: Seq<Term>, how: How)
    requires
        parts.len() == 5,
        compares(parts[0], of.formal(), op, each_json(values), how.missing.formal()),
        get(parts[1], "from"@) == get(parts[0], "from"@),
        get(parts[2], "from"@) == get(parts[1], "from"@),
        get(parts[3], "from"@) == get(parts[2], "from"@),
        get(parts[4], "from"@) == get(parts[3], "from"@),
    ensures
        get(parts[4], "from"@) is None,
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    lemma_plain_options(parts[0], of.formal(), op, each_json(values), how.missing.formal());
}

/// A list with a member put in it is read as `present` of what it was.
proof fn lemma_if_empty(of: formal::Json, first: formal::Json, r: formal::Json, p: means::Predicate)
    requires
        first == one_json("present"@, of),
        put_in(first, "empty_list"@, formal::Json::Bool(true), r),
        says(r, p),
    ensures
        p matches means::Predicate::Present(x, empty) && says_term(of, x) && empty
            == means::Choice::Set(true),
{
    letters!["all" "any" "not" "settle" "lit" "present" "empty_list"];
    let deep = lemma_read(r, p);
    lemma_one("present"@, of);
    reveal(form::predicate_form);
    reveal(says_term);
    lemma_yes();
}

/// Whether two values are decided to be so beside each other under an operator,
/// or decided not to be.
pub open spec fn decided(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    to: Option<As>,
    a: Value,
    b: Value,
    is: bool,
) -> bool {
    compare(e, own, asking(op, case, to), a, b) == if is {
        Said::True
    } else {
        Said::False
    }
}

/// A test that has only an operator, a letter case and a conversion.
pub open spec fn asking(op: means::Op, case: Case, to: Option<As>) -> means::Test {
    means::Test {
        convert: match to {
            Some(to) => Some(means::Choice::Set(to)),
            None => None,
        },
        ..plain(op, case)
    }
}

/// The values a test compares with: those of a list stand for themselves, and
/// an empty one is none.
pub open spec fn against(values: Seq<Value>) -> Seq<Value> {
    compared_with(values, Elements::Any)
}

/// Whether one value is decided so beside all of some, or beside one of them.
pub open spec fn beside(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    to: Option<As>,
    a: Value,
    values: Seq<Value>,
    is: bool,
    each: bool,
) -> bool {
    if each {
        forall|j: int|
            0 <= j < values.len() ==> decided(e, own, op, case, to, a, #[trigger] values[j], is)
    } else {
        exists|j: int|
            0 <= j < values.len() && decided(e, own, op, case, to, a, #[trigger] values[j], is)
    }
}

/// Whether a value's comparisons come to `is`, before a negation. For `true`
/// each of those that have to match is so, and for `false` one of them is not.
pub open spec fn comes_to(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    how: How,
    v: Value,
    values: Seq<Value>,
    is: bool,
) -> bool {
    let of = listed(one(v));
    &&& of.len() > 0
    &&& if (how.every == Some(true)) == is {
        forall|i: int|
            0 <= i < of.len() ==> beside(
                e,
                own,
                op,
                case,
                how.converted,
                #[trigger] of[i],
                values,
                is,
                how.all == is,
            )
    } else {
        exists|i: int|
            0 <= i < of.len() && beside(
                e,
                own,
                op,
                case,
                how.converted,
                #[trigger] of[i],
                values,
                is,
                how.all == is,
            )
    }
}

/// Whether a test holds of a value beside these: its comparisons come to what
/// it asks. One that takes what is undecided asks that they do not come to
/// the opposite.
pub open spec fn passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    how: How,
    v: Value,
    values: Seq<Value>,
) -> bool {
    let none = values.len() == 0;
    let values = against(values);
    if none {
        // Nothing to compare: `all` of it is true, and `any` false.
        how.all != how.negated
    } else if one(v) is Missing && exists|j: int|
        0 <= j < values.len() && (#[trigger] values[j]) is Missing {
        how.missing is True
    } else if how.missing is True {
        !comes_to(e, own, op, case, how, v, values, how.negated)
    } else {
        comes_to(e, own, op, case, how, v, values, !how.negated)
    }
}

/// What one value says beside some.
spec fn matching(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    a: Value,
    values: Seq<Value>,
) -> Said {
    let of = values.map_values(|v: Value| compare(e, own, p, a, v));
    if taken(e, p.matches) is Any {
        any(of)
    } else {
        all(of)
    }
}

/// `any` and `all` of some truth values, each way.
proof fn lemma_joined(of: Seq<Said>)
    ensures
        any(of) is True <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True,
        any(of) is False <==> forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is False,
        all(of) is True <==> forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is True,
        all(of) is False <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False,
{
    assert forall|i: int| 0 <= i < of.len() implies of.contains(#[trigger] of[i]) by {}
}

/// A comparison reads the operator of a test, its letter case and its
/// conversion, and nothing else of it.
proof fn lemma_asking(e: Env, own: Map<Text, Text>, p: means::Test, how: How, a: Value)
    requires
        put_so(p, how),
    ensures
        forall|b: Value| #[trigger]
            compare(e, own, asking(p.op, taken(e, p.case), how.converted), a, b) == compare(
                e,
                own,
                p,
                a,
                b,
            ),
{
}

/// What it says is `is` exactly when `beside` says so.
proof fn lemma_matching(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: How,
    a: Value,
    values: Seq<Value>,
    is: bool,
)
    requires
        put_so(p, how),
    ensures
        (matching(e, own, p, a, values) == if is {
            Said::True
        } else {
            Said::False
        }) == beside(e, own, p.op, taken(e, p.case), how.converted, a, values, is, how.all == is),
{
    hide(compare);
    let (case, to) = (taken(e, p.case), how.converted);
    let of = values.map_values(|v: Value| compare(e, own, p, a, v));
    lemma_asking(e, own, p, how, a);
    lemma_joined(of);
    assert forall|j: int| 0 <= j < values.len() implies #[trigger] decided(
        e,
        own,
        p.op,
        case,
        to,
        a,
        values[j],
        is,
    ) == (of[j] == if is {
        Said::True
    } else {
        Said::False
    }) by {}
    if exists|j: int|
        0 <= j < values.len() && decided(e, own, p.op, case, to, a, #[trigger] values[j], is) {
        let j = choose|j: int|
            0 <= j < values.len() && decided(e, own, p.op, case, to, a, #[trigger] values[j], is);
        assert(of[j] == compare(e, own, p, a, values[j]));
    }
    if forall|j: int|
        0 <= j < values.len() ==> decided(e, own, p.op, case, to, a, #[trigger] values[j], is) {
        assert forall|j: int| 0 <= j < of.len() implies #[trigger] of[j] == if is {
            Said::True
        } else {
            Said::False
        } by {
            assert(decided(e, own, p.op, case, to, a, values[j], is));
        }
    }
}

/// What the elements of a value say, put together, is `is` exactly when
/// `comes_to` says so.
proof fn lemma_comes(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: How,
    v: Value,
    values: Seq<Value>,
    is: bool,
)
    requires
        put_so(p, how),
        listed(one(v)).len() > 0,
    ensures
        ({
            let said = listed(one(v)).map_values(|t: Value| matching(e, own, p, t, values));
            (if how.every == Some(true) {
                all(said)
            } else {
                any(said)
            }) == if is {
                Said::True
            } else {
                Said::False
            }
        }) == comes_to(e, own, p.op, taken(e, p.case), how, v, values, is),
{
    hide(beside);
    let of = listed(one(v));
    let said = of.map_values(|t: Value| matching(e, own, p, t, values));
    let case = taken(e, p.case);
    let want = if is {
        Said::True
    } else {
        Said::False
    };
    lemma_joined(said);
    assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] said[i]) == want) == beside(
        e,
        own,
        p.op,
        case,
        how.converted,
        of[i],
        values,
        is,
        how.all == is,
    ) by {
        lemma_matching(e, own, p, how, of[i], values, is);
    }
    if exists|i: int|
        0 <= i < of.len() && beside(
            e,
            own,
            p.op,
            case,
            how.converted,
            #[trigger] of[i],
            values,
            is,
            how.all == is,
        ) {
        let i = choose|i: int|
            0 <= i < of.len() && beside(
                e,
                own,
                p.op,
                case,
                how.converted,
                #[trigger] of[i],
                values,
                is,
                how.all == is,
            );
        assert(said[i] == want);
    }
    if forall|i: int|
        0 <= i < of.len() ==> beside(
            e,
            own,
            p.op,
            case,
            how.converted,
            #[trigger] of[i],
            values,
            is,
            how.all == is,
        ) {
        assert forall|i: int| 0 <= i < said.len() implies #[trigger] said[i] == want by {
            assert(beside(e, own, p.op, case, how.converted, of[i], values, is, how.all == is));
        }
    }
    if forall|i: int| 0 <= i < said.len() ==> (#[trigger] said[i]) == want {
        assert forall|i: int| 0 <= i < of.len() implies beside(
            e,
            own,
            p.op,
            case,
            how.converted,
            #[trigger] of[i],
            values,
            is,
            how.all == is,
        ) by {
            assert(said[i] == want);
        }
    }
}

/// A test is true exactly when `passes` says so.
pub proof fn lemma_passes(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: How,
    v: Value,
    values: Seq<Value>,
)
    requires
        put_so(p, how),
    ensures
        test(e, own, p, v, values) is True == passes(
            e,
            own,
            p.op,
            taken(e, p.case),
            how,
            v,
            values,
        ),
{
    hide(compare);
    reveal(test);
    let given = against(values);
    let each_one = |t: Value| matching(e, own, p, t, given);
    let inner = |t: Value|
        {
            let each = given.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert(inner =~= each_one);
    assert(compared_with(values, taken(e, p.elements)) == given);
    lemma_compared_some(values, Elements::Any);
    let t = one(v);
    let of = listed(t);
    if values.len() == 0 {
        let none = given.map_values(|b: Value| compare(e, own, p, t, b));
        assert(none =~= Seq::empty());
        assert(each_one(t) == if how.all {
            Said::True
        } else {
            Said::False
        });
    } else if of.len() > 0 {
        lemma_comes(e, own, p, how, v, given, true);
        lemma_comes(e, own, p, how, v, given, false);
        if !(t is List) {
            let said = of.map_values(each_one);
            assert(said =~= seq![matching(e, own, p, t, given)]);
            lemma_joined(said);
            assert(said[0] == matching(e, own, p, t, given));
        }
    }
}

/// A test tells what `passes` says.
pub proof fn lemma_made_so_tells(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    how: How,
    at: Scope,
    v: Value,
    values: Seq<Value>,
)
    requires
        made_so(p, of, op, given, how),
        worth(w, of, at, v),
        given.len() == values.len(),
        forall|i: int| 0 <= i < given.len() ==> worth(w, #[trigger] given[i], at, values[i]),
    ensures
        p matches means::Predicate::Test(t) && tells(
            w,
            p,
            at,
            passes(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), how, v, values),
        ),
{
    let t = p->Test_0;
    let holds = passes(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), how, v, values);
    assert(gives(w, t.test, at, v));
    assert forall|i: int| 0 <= i < values.len() implies gives(
        w,
        #[trigger] t.values[i],
        at,
        values[i],
    ) by {
        assert(worth(w, given[i], at, values[i]));
    }
    reveal(tells);
    reveal(gives);
    lemma_passes(w.env, w.module.tokenizers, t, how, v, values);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(s)
        && (s is True <==> holds)) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, t.values[i], at, values[i]));
        }
        if let Ok(all) = each(values.len(), f) {
            assert forall|i: int| 0 <= i < all.len() implies all[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(all[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, t.values[i], at, values[i]));
            }
            assert(all =~= values);
        }
    }
}

/// `every` holds when each element of the value does; of no value it is
/// unknown, and of an empty list it holds.
pub proof fn lemma_every_tells(
    w: World,
    x: means::Term,
    name: Text,
    p: means::Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        gives(w, x, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) ==> tells(
                w,
                p,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        tells(
            w,
            means::Predicate::Every(x, name, Box::new(p)),
            at,
            !(v is Missing) && forall|i: int|
                0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i]),
        ),
{
    reveal(tells);
    reveal(gives);
    let holds = !(v is Missing) && forall|i: int|
        0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i]);
    let whole = means::Predicate::Every(x, name, Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, whole, here) matches Ok(
        t,
    ) && (t is True <==> holds)) by {
        lemma_pred(w, whole, here);
        reveal(over_elements);
        assert(alike(here.part(0), at));
        let says = saying(w, p);
        let f = |i: int| says(here.part(1).element(i as nat, name, listed(v)[i]));
        lemma_each(listed(v).len(), f);
        assert forall|i: int| 0 <= i < listed(v).len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1), at));
            let there = here.part(1).element(i as nat, name, listed(v)[i]);
            assert(tells(w, p, there, hold(listed(v)[i])));
            assert(alike(there, there));
        }
        if term(w, x, here.part(0)) is Ok && !(v is Missing) {
            if let Ok(of) = each(listed(v).len(), f) {
                assert(over_elements(term(w, x, here.part(0)), name, says, here) == Ok::<
                    Option<Seq<Said>>,
                    Stop,
                >(Some(of)));
                assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
                    <==> hold(listed(v)[i])) by {
                    assert(alike(here.part(1), at));
                    let there = here.part(1).element(i as nat, name, listed(v)[i]);
                    assert(tells(w, p, there, hold(listed(v)[i])));
                    assert(alike(there, there));
                    assert(f(i) == Ok::<Said, Stop>(of[i]));
                }
                lemma_joined(of);
                if holds {
                    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]) is True by {
                        assert(hold(listed(v)[i]));
                    }
                } else {
                    let i = choose|i: int|
                        0 <= i < listed(v).len() && !hold(#[trigger] listed(v)[i]);
                    assert(!(of[i] is True));
                }
            }
        }
    }
}

/// `present` where an empty list is a value holds when there is one.
pub proof fn lemma_there_if_empty_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(w, means::Predicate::Present(x, means::Choice::Set(true)), at, !(v is Missing)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(true));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> !(v is Missing))) by {
        lemma_pred(w, p, here);
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;
    use opentide_mir::{Json, Kind};

    fn made(how: How) -> Vec<(String, String)> {
        let (of, values) = (Term::field("a", None), vec![Term::text("b")]);
        let made = tested(of, Op::Eq(None), values, how);
        members(made.draft())
    }

    fn members(of: &Json) -> Vec<(String, String)> {
        let Kind::Object(all) = &of.kind else {
            return Vec::new();
        };
        let word = |of: &Json| match &of.kind {
            Kind::Str(text) => text.clone(),
            Kind::Bool(is) => is.to_string(),
            _ => "...".to_owned(),
        };
        all.iter().map(|(k, v)| (k.clone(), word(v))).collect()
    }

    fn beyond_a_test(how: How) -> Vec<(String, String)> {
        made(how).split_off(3)
    }

    fn pairs(of: &[(&str, &str)]) -> Vec<(String, String)> {
        let own = |(k, v): &(&str, &str)| ((*k).to_owned(), (*v).to_owned());
        of.iter().map(own).collect()
    }

    #[test]
    fn a_test_says_only_what_is_not_the_default() {
        let usual = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        assert_eq!(beyond_a_test(usual), pairs(&[("missing", "false")]));
        let whole = How {
            all: true,
            every: Some(true),
            converted: Some(As::Number),
            negated: true,
            missing: Truth::True,
        };
        let said = [
            ("missing", "true"),
            ("match", "all"),
            ("elements", "all"),
            ("as", "number"),
            ("negated", "true"),
        ];
        assert_eq!(beyond_a_test(whole), pairs(&said));
        let any = How {
            every: Some(false),
            ..usual
        };
        let said = [("missing", "false"), ("elements", "any")];
        assert_eq!(beyond_a_test(any), pairs(&said));
    }

    #[test]
    fn an_empty_list_is_there() {
        let made = there_if_empty(Term::field("a", None));
        let said = pairs(&[("present", "..."), ("empty_list", "true")]);
        assert_eq!(members(made.draft()), said);
    }
}
