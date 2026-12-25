//! One test: a field beside some values, one of which is enough.
//!
//! What is proved: it comes to what `meaning` says of the field, whatever the product answers for
//! a field that is missing and for one of several values. What Sigma leaves open is an open value
//! of the test, and the definition reads each as the candidates that are written here.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::as_one;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, answer, over_values, some, undecided};
use super::unknown;
use crate::form::{Choice, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each as each_json, lemma_plain_options, lemma_several,
    lemma_test, op_says, put_in, says, says_term, several,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_test_comes, only};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::{As, Case, Elements, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, candidate, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Quantor;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// An open value of Sigma's profile that is one of these.
pub(super) open spec fn one_of<T>(name: Text, of: Seq<T>) -> means::Choice<T> {
    means::Choice::Open(means::Open { id: "sigma:"@ + name, candidates: Some(of) })
}

/// What a field of several values does.
pub(super) open spec fn ways() -> Seq<Elements> {
    seq![Elements::Any, Elements::All, Elements::Single, Elements::Whole]
}

/// Whether a test has just these options.
pub(super) open spec fn put_so(t: means::Test, to: Option<As>, both: bool) -> bool {
    &&& t.matches == means::Choice::Set(Quantor::Any)
    &&& t.elements == one_of("lists"@, ways())
    &&& t.negated == means::Choice::Set(false)
    &&& t.missing == one_of("missing"@, seq![Truth::False, Truth::Unknown])
    &&& t.both_missing == if both {
        means::Choice::Set(Truth::True)
    } else {
        t.missing
    }
    &&& t.convert == match to {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// Whether a predicate is a test of a term against these, with these options.
pub(super) open spec fn asks_so(
    p: means::Predicate,
    of: Term,
    op: Op,
    values: Seq<Term>,
    to: Option<As>,
    both: bool,
) -> bool {
    &&& p matches means::Predicate::Test(t)
    &&& says_term(of.formal(), t.test)
    &&& op_says(op, t.op)
    &&& case_says(op, t.case)
    &&& t.values.len() == values.len()
    &&& forall|i: int| 0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), t.values[i])
    &&& put_so(t, to, both)
}

/// What an option adds to a test, where it adds any.
spec fn adds(of: formal::Json, key: Seq<char>, v: Option<formal::Json>, r: formal::Json) -> bool {
    match v {
        Some(v) => put_in(of, key, v, r),
        None => r == of,
    }
}

/// A test to which these options are added has them.
proof fn lemma_asks(
    parts: Seq<formal::Json>,
    of: Term,
    op: Op,
    values: Seq<Term>,
    missing: Choice<Truth>,
    lists: Choice<Elements>,
    whys: (crate::form::Unknown, crate::form::Unknown),
    to: Option<As>,
    both: bool,
    p: means::Predicate,
)
    requires
        parts.len() == 4,
        whys.0.name() == "sigma:"@ + "missing"@,
        whys.1.name() == "sigma:"@ + "lists"@,
        missing.formal() == crate::made::open_json(whys.0, each_json(seq![Truth::False, Truth::Unknown])),
        lists.formal() == crate::made::open_json(whys.1, each_json(ways())),
        compares(parts[0], of.formal(), op, each_json(values), missing.formal()),
        put_in(parts[0], "elements"@, lists.formal(), parts[1]),
        adds(parts[1], "as"@, match to {
            Some(to) => Some(to.formal()),
            None => None,
        }, parts[2]),
        adds(parts[2], "both_missing"@, if both {
            Some(Truth::True.formal())
        } else {
            None
        }, parts[3]),
        says(parts[3], p),
    ensures
        asks_so(p, of, op, values, to, both),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    let (first, last) = (parts[0], parts[3]);
    lemma_plain_options(first, of.formal(), op, each_json(values), missing.formal());
    lemma_test(first, last, of.formal(), op, each_json(values), missing.formal(), p);
    let t = p->Test_0;
    lemma_several(whys.0, seq![Truth::False, Truth::Unknown], t.missing);
    lemma_several(whys.1, ways(), t.elements);
    Truth::True.lemma_reads();
    if let Some(to) = to {
        to.lemma_reads();
    }
    let all = each_json(values)->List_0;
    assert forall|i: int| 0 <= i < values.len() implies says_term((#[trigger] values[i]).formal(), t.values[i]) by {
        assert(all[i] == values[i].formal());
    }
}

} // verus!

/// A test of a field against some values, one of which is enough. With `both`, it is true where the
/// field and one of the values are missing.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> asks_so(p, of, op, values@, to, both),
)]
pub(super) fn ask(of: Term, op: Op, values: Vec<Term>, to: Option<As>, both: bool) -> Predicate {
    let (why_missing, why_lists) = (unknown("missing"), unknown("lists"));
    let missing = Choice::one_of(&why_missing, vec![Truth::False, Truth::Unknown]);
    let lists = Choice::one_of(
        &why_lists,
        vec![
            Elements::Any,
            Elements::All,
            Elements::Single,
            Elements::Whole,
        ],
    );
    let first = Predicate::test(of, op, values, missing);
    proof_decl! { let ghost a = first.formal(); }
    let mut made = first.elements(lists);
    proof_decl! { let ghost b = made.formal(); }
    if let Some(to) = to {
        made = made.converted(to);
    }
    proof_decl! { let ghost c = made.formal(); }
    if both {
        made = made.both_missing(Truth::True);
    }
    proof! {
        let d = made.formal();
        assert(ways() =~= seq![Elements::Any, Elements::All, Elements::Single, Elements::Whole]);
        assert forall|p: means::Predicate| #[trigger] says(d, p) implies asks_so(p, of, op, values@, to, both) by {
            lemma_asks(seq![a, b, c, d], of, op, values@, missing, lists, (why_missing, why_lists), to, both, p);
        }
    }
    made
}

verus! {

/// What a test compares with, by what a field of several values does.
pub(super) open spec fn against(q: Asked, values: Seq<Value>) -> Seq<Value> {
    compared_with(values, ways()[answer(q, "lists"@, 4)])
}

/// What one value of a field says beside the values of a test.
pub(super) open spec fn beside_each(q: Asked, own: Map<Text, Text>, t: means::Test, values: Seq<Value>) -> spec_fn(Value) -> Truth {
    |a: Value| any(against(q, values).map_values(|b: Value| compare(q.env, own, t, a, b)))
}

/// Nothing is decided beside a value that is not there.
proof fn lemma_none(q: Asked, own: Map<Text, Text>, t: means::Test, values: Seq<Value>)
    requires
        against(q, values).len() > 0,
    ensures
        beside_each(q, own, t, values)(Value::Missing) is Unknown,
{
    hide(compared_with);
    let with = against(q, values);
    let none = with.map_values(|b: Value| compare(q.env, own, t, Value::Missing, b));
    assert forall|i: int| 0 <= i < none.len() implies #[trigger] none[i] == Truth::Unknown by {}
    assert(none.contains(none[0]));
}

/// What is open in a test, as it is answered.
proof fn lemma_taken(q: Asked, t: means::Test, to: Option<As>, both: bool)
    requires
        put_so(t, to, both),
    ensures
        taken(q.env, t.elements) == ways()[answer(q, "lists"@, 4)],
        taken(q.env, t.missing) == if answer(q, "missing"@, 2) == 0 {
            Truth::False
        } else {
            Truth::Unknown
        },
        taken(q.env, t.both_missing) == if both {
            Truth::True
        } else {
            taken(q.env, t.missing)
        },
        taken(q.env, t.matches) is Any,
        !taken(q.env, t.negated),
{
}

/// What a test says, by what its operator says of one value beside another.
pub(super) proof fn lemma_says(q: Asked, own: Map<Text, Text>, t: means::Test, to: Option<As>, both: bool, v: Value, values: Seq<Value>)
    requires
        put_so(t, to, both),
        against(q, values).len() > 0,
    ensures
        test(q.env, own, t, v, values) == if both && one(v) is Missing && exists|i: int| 0 <= i < against(q, values).len() && (#[trigger] against(q, values)[i]) is Missing {
            Truth::True
        } else {
            undecided(q, over_values(q, v, beside_each(q, own, t, values)))
        },
{
    hide(compare);
    hide(compared_with);
    hide(any);
    hide(all);
    hide(taken);
    reveal(test);
    let how = ways()[answer(q, "lists"@, 4)];
    let says = beside_each(q, own, t, values);
    lemma_taken(q, t, to, both);
    lemma_none(q, own, t, values);
    super::column::lemma_one_is_one(v);
    if let Value::List(items) = one(v) {
        let with = compared_with(values, how);
        let matching = |a: Value|
            {
                let each = with.map_values(|b: Value| compare(q.env, own, t, a, b));
                if taken(q.env, t.matches) is Any {
                    any(each)
                } else {
                    all(each)
                }
            };
        assert(items.map_values(matching) =~= items.map_values(says));
    }
}

/// Values that are there and are no lists are what a test compares with.
pub(super) proof fn lemma_plain_against(q: Asked, values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        against(q, values) == values,
{
    let how = ways()[answer(q, "lists"@, 4)];
    super::column::lemma_flat(values);
    let each = values.map_values(
        |v: Value|
            match one(v) {
                Value::List(items) => if items.len() == 0 {
                    seq![Value::Missing]
                } else {
                    items
                },
                v => seq![v],
            },
    );
    assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i]) == values[i] by {}
    assert(each =~= values.map_values(|v: Value| opentide_semantics::value::listed(v)));
    match how {
        Elements::Single => assert(compared_with(values, how) =~= values),
        _ => {},
    }
}

/// One of some values, however they are numbered.
pub(super) proof fn lemma_some<A>(values: Seq<Value>, says: spec_fn(Value) -> Truth, of: spec_fn(A) -> bool, each: spec_fn(A) -> Truth)
    requires
        forall|i: int| 0 <= i < values.len() ==> exists|a: A| #[trigger] of(a) && each(a) == says(#[trigger] values[i]),
        forall|a: A| #[trigger] of(a) ==> exists|i: int| 0 <= i < values.len() && each(a) == says(#[trigger] values[i]),
    ensures
        any(values.map_values(says)) == some(of, each),
{
    let all = values.map_values(says);
    assert forall|t: Truth| all.contains(t) == exists|a: A| #[trigger] of(a) && each(a) == t by {
        if all.contains(t) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == t;
            assert(says(values[i]) == t);
        }
        if exists|a: A| #[trigger] of(a) && each(a) == t {
            let a = choose|a: A| #[trigger] of(a) && each(a) == t;
            let i = choose|i: int| 0 <= i < values.len() && each(a) == says(#[trigger] values[i]);
            assert(all[i] == t);
        }
    }
    assert(all.contains(Truth::True) == exists|a: A| #[trigger] of(a) && each(a) is True);
    assert(all.contains(Truth::Unknown) == exists|a: A| #[trigger] of(a) && each(a) is Unknown);
}

} // verus!
