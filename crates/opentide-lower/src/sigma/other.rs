//! A field beside other fields of the same event: `fieldref`.
//!
//! What is proved: the test comes to what `meaning` says of the values that the others have,
//! whatever a product does with a field of several values, and with two that are both absent.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::{as_one, lemma_one_is_one};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Several, Sort, What, answer, any_case, as_other, beside, compared, field_of, is_nothing,
    is_theirs, of_sort, one_of_theirs, over_values, some, sort_of, theirs, undecided, values_of,
};
use super::sort::{Kind, is_a, letter_case};
#[cfg(verus_keep_ghost)]
use super::sort::{
    all_sound, cased_as, lemma_again, lemma_either, lemma_one_more, lemma_set, lemma_texts, picked,
    sort,
};
use super::test::ask;
#[cfg(verus_keep_ghost)]
use super::test::{
    against, asks_so, beside_each, converts, lemma_over, lemma_says, listed_as, ways,
};
use super::unknown;
use super::what::Made;
#[cfg(verus_keep_ghost)]
use super::what::{are, what};
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{case_says, op_says, opens, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_test_comes, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
use crate::words::As;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, on_texts, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};

verus! {

/// Whether a term is read as a field of the event.
spec fn is_field(of: Term, name: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means::Term::Field(name, None)
}

/// The name of another field.
spec fn name_of(of: What) -> Text {
    of->Other_0
}

/// What the fields have.
spec fn columns(q: Asked, of: Seq<What>) -> Seq<Value> {
    of.map_values(|w: What| field_of(q, name_of(w)))
}

/// Whether an operator is the one for a place in a text.
spec fn is_place(op: Op, before: bool, after: bool) -> bool {
    match (before, after) {
        (false, false) => op matches Op::Eq(Some(_)),
        (false, true) => op is Prefix,
        (true, false) => op is Suffix,
        (true, true) => op is Contains,
    }
}

/// What the fields have is what a test compares with: one more field, some more values.
proof fn lemma_columns(q: Asked, of: Seq<What>)
    ensures
        against(q, columns(q, of)).len() >= of.len(),
        forall|b: Value| #[trigger]
            against(q, columns(q, of)).contains(b) <==> exists|i: int|
                0 <= i < of.len() && values_of(q, name_of(#[trigger] of[i])).contains(b),
    decreases of.len(),
{
    let how = ways()[answer(q, "lists"@, 4)];
    let all = columns(q, of);
    if of.len() == 0 {
        assert(all =~= Seq::empty());
        lemma_against_none(q);
    } else {
        let (less, last) = (of.drop_last(), of.last());
        let (before, v) = (columns(q, less), field_of(q, name_of(last)));
        lemma_columns(q, less);
        assert(all =~= before.push(v));
        lemma_against_push(q, before, last);
        let (a, b) = (against(q, before), values_of(q, name_of(last)));
        assert(against(q, all) == a + b);
        assert forall|x: Value| #[trigger]
            against(q, all).contains(x) <==> exists|i: int|
                0 <= i < of.len() && values_of(q, name_of(#[trigger] of[i])).contains(x) by {
            if (a + b).contains(x) {
                let k = choose|k: int| 0 <= k < (a + b).len() && (a + b)[k] == x;
                if k < a.len() {
                    assert(a[k] == x);
                    assert(a.contains(x));
                    let i = choose|i: int|
                        0 <= i < less.len() && values_of(q, name_of(#[trigger] less[i])).contains(
                            x,
                        );
                    assert(of[i] == less[i]);
                } else {
                    assert(b[k - a.len()] == x);
                    assert(b.contains(x));
                    assert(of[of.len() - 1] == last);
                }
            }
            if exists|i: int|
                0 <= i < of.len() && values_of(q, name_of(#[trigger] of[i])).contains(x) {
                let i = choose|i: int|
                    0 <= i < of.len() && values_of(q, name_of(#[trigger] of[i])).contains(x);
                if i < less.len() {
                    assert(less[i] == of[i]);
                    assert(a.contains(x));
                    let k = choose|k: int| 0 <= k < a.len() && a[k] == x;
                    assert((a + b)[k] == x);
                } else {
                    let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
                    assert((a + b)[a.len() + k] == x);
                }
            }
        }
    }
}

/// With nothing there is nothing to compare with.
proof fn lemma_against_none(q: Asked)
    ensures
        against(q, Seq::empty()).len() == 0,
{
    let how = ways()[answer(q, "lists"@, 4)];
    let none = Seq::<Value>::empty();
    let each = none.map_values(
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
    assert(each =~= Seq::empty());
    assert(each.flatten() =~= Seq::empty());
}

/// One more field is what it has, after the others.
proof fn lemma_against_push(q: Asked, before: Seq<Value>, last: What)
    ensures
        against(q, before.push(field_of(q, name_of(last)))) == against(q, before) + values_of(
            q,
            name_of(last),
        ),
        values_of(q, name_of(last)).len() > 0,
{
    let how = ways()[answer(q, "lists"@, 4)];
    let v = field_of(q, name_of(last));
    lemma_one_is_one(opentide_semantics::value::column(Value::Map(q.row), name_of(last)));
    assert(one(v) == v);
    let each = |v: Value|
        match one(v) {
            Value::List(items) => if items.len() == 0 {
                seq![Value::Missing]
            } else {
                items
            },
            v => seq![v],
        };
    assert(before.push(v).map_values(each) =~= before.map_values(each).push(each(v)));
    before.map_values(each).lemma_flatten_push(each(v));
    assert(against(q, before.push(v)) =~= against(q, before) + values_of(q, name_of(last)));
}

/// The operator of a place is the one of the definition that says it.
proof fn lemma_place_op(op: Op, o: means::Op, before: bool, after: bool)
    requires
        op_says(op, o),
        is_place(op, before, after),
    ensures
        match (before, after) {
            (false, false) => o is Eq,
            (false, true) => o is Prefix,
            (true, false) => o is Suffix,
            (true, true) => o is Contains,
        },
{
}

/// Two texts stand beside each other as the operator of the place says.
proof fn lemma_beside_texts(
    q: Asked,
    own: Map<Text, Text>,
    o: means::Op,
    case: Case,
    before: bool,
    after: bool,
    a: Text,
    b: Text,
)
    requires
        match (before, after) {
            (false, false) => o is Eq,
            (false, true) => o is Prefix,
            (true, false) => o is Suffix,
            (true, true) => o is Contains,
        },
    ensures
        (if o is Eq {
            said(fold(case, a) == fold(case, b))
        } else {
            on_texts(q.env, own, o, case, a, b)
        }) == said(beside(fold(case, a), fold(case, b), before, after)),
{
    reveal(on_texts);
}

/// A constant that is no text is beside nothing.
proof fn lemma_no_text(q: Asked, own: Map<Text, Text>, t: means::Test, a: Value, b: Value)
    requires
        converts(t, Some(As::Str)),
        t.op is Eq || t.op is Prefix || t.op is Suffix || t.op is Contains,
        as_text(one(b)) is None,
    ensures
        compare(q.env, own, t, a, b) == Truth::Unknown,
{
}

/// Two values compared as texts say what the meaning does.
proof fn lemma_beside_one(
    q: Asked,
    own: Map<Text, Text>,
    t: means::Test,
    op: Op,
    case: Case,
    before: bool,
    after: bool,
    a: Value,
    b: Value,
)
    requires
        converts(t, Some(As::Str)),
        op_says(op, t.op),
        case_says(op, t.case),
        cased_as(q, op, case),
        is_place(op, before, after),
    ensures
        compare(q.env, own, t, a, b) == is_theirs(case, before, after, a)(b),
{
    hide(compare);
    lemma_one_is_one(a);
    lemma_one_is_one(b);
    assert(taken(q.env, t.case) == case);
    lemma_place_op(op, t.op, before, after);
    match as_text(b) {
        Some(text) => {
            lemma_texts(q, own, t, a, b, text);
            if let Some(mine) = as_text(a) {
                lemma_beside_texts(q, own, t.op, case, before, after, mine, text);
            }
        },
        None => {
            assert(as_text(one(b)) is None);
            lemma_no_text(q, own, t, a, b);
        },
    }
}

/// The same of one truth value.
proof fn lemma_has(
    with: Seq<Value>,
    all: Seq<Truth>,
    have: spec_fn(Value) -> bool,
    each: spec_fn(Value) -> Truth,
    t: Truth,
)
    requires
        all.len() == with.len(),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] == each(with[i]),
        forall|b: Value| #[trigger] have(b) <==> with.contains(b),
    ensures
        all.contains(t) == exists|b: Value| #[trigger] have(b) && each(b) == t,
{
    if all.contains(t) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == t;
        assert(all[i] == each(with[i]));
        assert(with.contains(with[i]));
        assert(have(with[i]));
    }
    if exists|b: Value| #[trigger] have(b) && each(b) == t {
        let b = choose|b: Value| #[trigger] have(b) && each(b) == t;
        assert(with.contains(b));
        let i = choose|i: int| 0 <= i < with.len() && with[i] == b;
        assert(all[i] == t);
    }
}

/// What is said of some values, one of which is enough, is said of what they are.
proof fn lemma_one_of(
    with: Seq<Value>,
    all: Seq<Truth>,
    have: spec_fn(Value) -> bool,
    each: spec_fn(Value) -> Truth,
)
    requires
        all.len() == with.len(),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] == each(with[i]),
        forall|b: Value| #[trigger] have(b) <==> with.contains(b),
    ensures
        any(all) == some(have, each),
{
    lemma_has(with, all, have, each, Truth::True);
    lemma_has(with, all, have, each, Truth::Unknown);
    assert(all.contains(Truth::True) == exists|b: Value| #[trigger] have(b) && each(b) is True);
    assert(all.contains(Truth::Unknown) == exists|b: Value| #[trigger]
        have(b) && each(b) is Unknown);
}

/// And so a test says of each value.
proof fn lemma_each_beside(
    q: Asked,
    own: Map<Text, Text>,
    t: means::Test,
    op: Op,
    case: Case,
    before: bool,
    after: bool,
    of: Seq<What>,
    set: Several,
    a: Value,
)
    requires
        converts(t, Some(As::Str)),
        op_says(op, t.op),
        case_says(op, t.case),
        cased_as(q, op, case),
        is_place(op, before, after),
        listed_as(of, set),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Other,
    ensures
        beside_each(q, own, t, columns(q, of))(a) == one_of_theirs(q, set, case, before, after)(a),
{
    hide(compare);
    hide(compared_with);
    lemma_columns(q, of);
    let with = against(q, columns(q, of));
    let all = with.map_values(|b: Value| compare(q.env, own, t, a, b));
    let (have, each) = (theirs(q, set), is_theirs(case, before, after, a));
    lemma_have(q, of, set);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == each(with[i]) by {
        lemma_beside_one(q, own, t, op, case, before, after, a, with[i]);
    }
    lemma_one_of(with, all, have, each);
}

/// What a test compares with is what the fields have.
proof fn lemma_have(q: Asked, of: Seq<What>, set: Several)
    requires
        listed_as(of, set),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Other,
    ensures
        forall|b: Value| #[trigger] theirs(q, set)(b) <==> against(q, columns(q, of)).contains(b),
{
    hide(compared_with);
    lemma_columns(q, of);
    let with = against(q, columns(q, of));
    assert forall|b: Value| #[trigger] theirs(q, set)(b) <==> with.contains(b) by {
        if with.contains(b) {
            let i = choose|i: int|
                0 <= i < of.len() && values_of(q, name_of(#[trigger] of[i])).contains(b);
            assert(set(of[i]));
        }
        if theirs(q, set)(b) {
            let w = choose|w: What| #[trigger]
                set(w) && (w matches What::Other(name, ..) && values_of(q, name).contains(b));
            let i = choose|i: int| 0 <= i < of.len() && w == #[trigger] of[i];
            assert(values_of(q, name_of(of[i])).contains(b));
        }
    }
}

/// What a test with other fields says; with `both`, two that are both absent are equal.
spec fn says_other(
    q: Asked,
    v: Value,
    set: Several,
    case: Case,
    before: bool,
    after: bool,
    both: bool,
) -> Truth {
    if both && one(v) is Missing && theirs(q, set)(Value::Missing) {
        Truth::True
    } else {
        undecided(q, over_values(q, v, one_of_theirs(q, set, case, before, after)))
    }
}

/// A test against fields comes to that.
proof fn lemma_fields(
    q: Asked,
    w: World,
    r: Predicate,
    subject: Term,
    op: Op,
    terms: Seq<Term>,
    both: bool,
    at: Scope,
    v: Value,
    case: Case,
    before: bool,
    after: bool,
    of: Seq<What>,
    set: Several,
)
    requires
        w.env == q.env,
        at.row == q.row,
        as_one(w, subject, at, v),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> asks_so(p, subject, op, terms, Some(As::Str), both),
        terms.len() == of.len(),
        terms.len() > 0,
        forall|i: int| 0 <= i < terms.len() ==> is_field(#[trigger] terms[i], name_of(of[i])),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Other,
        cased_as(q, op, case),
        is_place(op, before, after),
        listed_as(of, set),
    ensures
        may_be(w, r, at, only(says_other(q, v, set, case, before, after, both))),
{
    hide(compare);
    hide(compared_with);
    let own = w.module.tokenizers;
    let values = columns(q, of);
    let u = choose|u: Value| #[trigger] worth(w, subject, at, u) && one(u) == one(v);
    lemma_columns(q, of);
    lemma_have(q, of, set);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        only(says_other(q, v, set, case, before, after, both)),
    ) by {
        let t = p->Test_0;
        assert forall|i: int| 0 <= i < values.len() implies gives(
            w,
            #[trigger] t.values[i],
            at,
            values[i],
        ) by {
            assert(says_term(terms[i].formal(), t.values[i]));
            lemma_plain_gives(w, t.values[i], at, values[i]);
        }
        lemma_test_comes(w, t, at, u, values);
        lemma_says(q, own, t, Some(As::Str), both, u, values);
        let (mine, theirs_say) = (
            beside_each(q, own, t, values),
            one_of_theirs(q, set, case, before, after),
        );
        assert forall|a: Value| #[trigger] mine(a) == theirs_say(a) by {
            lemma_each_beside(q, own, t, op, case, before, after, of, set, a);
        }
        lemma_over(q, v, mine, theirs_say);
        let with = against(q, values);
        assert((exists|i: int| 0 <= i < with.len() && (#[trigger] with[i]) is Missing) == theirs(
            q,
            set,
        )(Value::Missing)) by {
            if exists|i: int| 0 <= i < with.len() && (#[trigger] with[i]) is Missing {
                let i = choose|i: int| 0 <= i < with.len() && (#[trigger] with[i]) is Missing;
                assert(with.contains(with[i]));
            }
        }
    }
}

} // verus!

/// The fields of a kind.
#[verus_spec(r =>
    requires
        all_sound(all@),
        kind is Others,
    ensures
        r@.len() == picked(all@, sort(kind)).len(),
        forall|i: int| 0 <= i < r@.len() ==> is_field(#[trigger] r@[i], name_of(picked(all@, sort(kind))[i])),
)]
#[expect(
    clippy::collapsible_if,
    reason = "the prover reads no `let` in a condition with more"
)]
fn terms(all: &[Made], kind: Kind) -> Vec<Term> {
    let mut out = Vec::new();
    let mut n = 0;
    proof! { assert(all@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            kind is Others,
            out@.len() == picked(all@.take(n as int), sort(kind)).len(),
            forall|i: int| 0 <= i < out@.len() ==> is_field(#[trigger] out@[i], name_of(picked(all@.take(n as int), sort(kind))[i])),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { lemma_one_more(all@, n as int, sort(kind)); }
        if is_a(&all[n], kind) {
            if let Made::Field(name, ..) = &all[n] {
                out.push(Term::field(name, None));
            }
        }
        n += 1;
    }
    proof! { assert(all@.take(n as int) =~= all@); }
    out
}

/// The operator for a place in a text.
#[verus_spec(r =>
    ensures
        is_place(r, before, after),
        forall|q: Asked| #[trigger] cased_as(q, r, case_so(q, exact)),
)]
fn place(before: bool, after: bool, exact: bool) -> Op {
    let case = letter_case(!exact, false);
    match (before, after) {
        (false, false) => Op::Eq(Some(case)),
        (false, true) => Op::Prefix(case),
        (true, false) => Op::Suffix(case),
        (true, true) => Op::Contains(case),
    }
}

verus! {

/// The letter case of a test with other fields.
spec fn case_so(q: Asked, exact: bool) -> Case {
    if exact {
        Case::Exact
    } else {
        any_case(q)
    }
}

/// What the meaning says, by the product's answer for two that are both absent.
proof fn lemma_as_other(q: Asked, v: Value, all: Several, before: bool, after: bool, exact: bool)
    ensures
        ({
            let set = of_sort(all, Sort::Others(before, after));
            compared(q, v, all, Sort::Others(before, after), exact) == says_other(
                q,
                v,
                set,
                case_so(q, exact),
                before,
                after,
                answer(q, "fieldref"@, 2) == 1,
            )
        }),
{
    hide(over_values);
    hide(one_of_theirs);
}

} // verus!

verus! {

/// Two tests, one for each answer of a product for two that are both absent, come to what the
/// meaning says.
proof fn lemma_others(
    q: Asked,
    w: World,
    r: Predicate,
    why: Unknown,
    tests: (Predicate, Predicate),
    subjects: (Term, Term),
    ops: (Op, Op),
    terms: (Seq<Term>, Seq<Term>),
    at: Scope,
    v: Value,
    all: Seq<Made>,
    set: Several,
    places: (bool, bool),
    exact: bool,
)
    requires
        w.env == q.env,
        at.row == q.row,
        why.name() == "sigma:"@ + "fieldref"@,
        subjects.0.formal() == subjects.1.formal(),
        as_one(w, subjects.1, at, v),
        are(all, set),
        picked(all, Sort::Others(places.0, places.1)).len() > 0,
        are_named(terms.0, picked(all, Sort::Others(places.0, places.1))),
        are_named(terms.1, picked(all, Sort::Others(places.0, places.1))),
        is_place(ops.0, places.0, places.1),
        is_place(ops.1, places.0, places.1),
        cased_as(q, ops.0, case_so(q, exact)),
        cased_as(q, ops.1, case_so(q, exact)),
        forall|p: means::Predicate| #[trigger]
            says(tests.0.formal(), p) ==> asks_so(
                p,
                subjects.0,
                ops.0,
                terms.0,
                Some(As::Str),
                false,
            ),
        forall|p: means::Predicate| #[trigger]
            says(tests.1.formal(), p) ==> asks_so(
                p,
                subjects.1,
                ops.1,
                terms.1,
                Some(As::Str),
                true,
            ),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                tests.0.formal(),
                tests.1.formal(),
            )),
    ensures
        may_be(w, r, at, only(compared(q, v, set, Sort::Others(places.0, places.1), exact))),
{
    hide(may_be);
    hide(compared);
    hide(says_other);
    hide(asks_so);
    let (before, after) = places;
    let sort = Sort::Others(before, after);
    let (of, group, case) = (picked(all, sort), of_sort(set, sort), case_so(q, exact));
    lemma_again(w, subjects.1, subjects.0, at, v);
    lemma_set(all, set, sort);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]) is Other by {
        assert(group(of[i]));
        assert(sort_of(of[i]) == sort);
    }
    let say = |both: bool| says_other(q, v, group, case, before, after, both);
    lemma_fields(
        q,
        w,
        tests.0,
        subjects.0,
        ops.0,
        terms.0,
        false,
        at,
        v,
        case,
        before,
        after,
        of,
        group,
    );
    lemma_fields(
        q,
        w,
        tests.1,
        subjects.1,
        ops.1,
        terms.1,
        true,
        at,
        v,
        case,
        before,
        after,
        of,
        group,
    );
    lemma_either(q, w, r, why, "fieldref"@, tests.0, tests.1, at, say(false), say(true));
    lemma_as_other(q, v, set, before, after, exact);
}

/// Whether a test comes to what the meaning says of the other fields among some things.
#[verifier::opaque]
pub(super) open spec fn says_others(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    places: (bool, bool),
    exact: bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && at.row == q.row && #[trigger] as_one(w, subject, at, v) && #[trigger] are(
            all,
            set,
        ) ==> may_be(
            w,
            r,
            at,
            only(#[trigger] compared(q, v, set, Sort::Others(places.0, places.1), exact)),
        )
}

/// So they do of every value and row.
proof fn lemma_others_say(
    r: Predicate,
    why: Unknown,
    tests: (Predicate, Predicate),
    subjects: (Term, Term),
    ops: (Op, Op),
    terms: (Seq<Term>, Seq<Term>),
    all: Seq<Made>,
    places: (bool, bool),
    exact: bool,
)
    requires
        why.name() == "sigma:"@ + "fieldref"@,
        subjects.0.formal() == subjects.1.formal(),
        picked(all, Sort::Others(places.0, places.1)).len() > 0,
        are_named(terms.0, picked(all, Sort::Others(places.0, places.1))),
        are_named(terms.1, picked(all, Sort::Others(places.0, places.1))),
        is_place(ops.0, places.0, places.1),
        is_place(ops.1, places.0, places.1),
        forall|q: Asked| #[trigger] cased_as(q, ops.0, case_so(q, exact)),
        forall|q: Asked| #[trigger] cased_as(q, ops.1, case_so(q, exact)),
        forall|p: means::Predicate| #[trigger]
            says(tests.0.formal(), p) ==> asks_so(
                p,
                subjects.0,
                ops.0,
                terms.0,
                Some(As::Str),
                false,
            ),
        forall|p: means::Predicate| #[trigger]
            says(tests.1.formal(), p) ==> asks_so(
                p,
                subjects.1,
                ops.1,
                terms.1,
                Some(As::Str),
                true,
            ),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                tests.0.formal(),
                tests.1.formal(),
            )),
    ensures
        says_others(r, subjects.1, all, places, exact),
{
    hide(may_be);
    hide(compared);
    hide(asks_so);
    hide(as_one);
    hide(are);
    hide(cased_as);
    reveal(says_others);
    let sort = Sort::Others(places.0, places.1);
    assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && at.row == q.row && #[trigger] as_one(w, subjects.1, at, v)
            && #[trigger] are(all, set) implies may_be(
        w,
        r,
        at,
        only(#[trigger] compared(q, v, set, sort, exact)),
    ) by {
        assert(cased_as(q, ops.0, case_so(q, exact)));
        assert(cased_as(q, ops.1, case_so(q, exact)));
        lemma_others(q, w, r, why, tests, subjects, ops, terms, at, v, all, set, places, exact);
    }
}

/// Whether some terms are the fields that some things name.
spec fn are_named(terms: Seq<Term>, of: Seq<What>) -> bool {
    &&& terms.len() == of.len()
    &&& forall|i: int| 0 <= i < terms.len() ==> is_field(#[trigger] terms[i], name_of(of[i]))
}

} // verus!

/// The test of the other fields.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, Sort::Others(before, after)).len() > 0,
    ensures
        says_others(r, subject, all@, (before, after), exact),
)]
pub(super) fn others(
    subject: Term,
    all: &[Made],
    before: bool,
    after: bool,
    exact: bool,
) -> Predicate {
    let kind = Kind::Others(before, after);
    let again = subject.again();
    let (a, b) = (terms(all, kind), terms(all, kind));
    let (op_a, op_b) = (place(before, after, exact), place(before, after, exact));
    proof_decl! { let ghost (a_is, b_is, op_a_is, op_b_is) = (a@, b@, op_a, op_b); }
    let first = ask(again, op_a, a, Some(As::Str), false);
    let other = ask(subject, op_b, b, Some(As::Str), true);
    let why = unknown("fieldref");
    let r = Predicate::open(&why, first, other);
    proof! {
        lemma_others_say(r, why, (first, other), (again, subject), (op_a_is, op_b_is), (a_is, b_is), all@, (before, after), exact);
    }
    r
}
