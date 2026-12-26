//! Comparisons, patterns, lists and Search's grouped fields.
//!
//! Proved: [`Compare::read`] keeps a comparison's sense, [`Compare::swapped`]
//! is it with its sides the other way round, and [`compared_terms`] makes of two
//! terms what [`meaning::compared`](super::meaning::compared) says of their
//! values. [`matched`] and [`regexed`] are a `/regex/` test, [`text_term`] a
//! text with the reading that is taken.
//!
//! Left out of the theorems:
//! - `<`, `<=`, `>` and `>=` between texts where the case is folded (`nocase`,
//!   or Search's open case): we compare them with their letter case. // left out: #TODO-1
//! - a window's bound beside a text with an escape that no page has: the text is
//!   not converted to a time. // left out: #TODO-2
//!
//! Verus: pending #5246
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, on_texts, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any as some_true;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Text, Value, key_lists, key_maps, keys, one, texts, turned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
use opentide_yaral::reading::{Call, Kind, Part, Sign, Within};
use vstd::prelude::*;

use super::expr::{is_literal, regex_literal};
#[cfg(verus_keep_ghost)]
use super::kinds::{case_json, reads_case};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::fields::{self, Raw};
use super::funcs::string_of;
use super::kinds::{pattern_case, unknown};
use super::kinds::Typed;
use super::{Ctx, Lowering};
use crate::form::{Choice, Constant, Op, Predicate, Term, Unknown, Value as _, list, object, text};
use crate::form::Via;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each, lemma_dressed_term, lemma_plain_options, lemma_test,
    op_says, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_plain_gives, second, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words;
use crate::words::{As, Case, Dialect, Span, Truth};

/// What a comparison's operator is, with its sense.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

verus! {

impl Compare {
    /// The sign that is written for it.
    pub(super) open spec fn sign(self) -> Sign {
        match self {
            Compare::Eq => Sign::Eq,
            Compare::Ne => Sign::Ne,
            Compare::Lt => Sign::Lt,
            Compare::Le => Sign::Le,
            Compare::Gt => Sign::Gt,
            Compare::Ge => Sign::Ge,
        }
    }

    /// Whether it asks for the same value, or for another.
    pub(super) open spec fn equality(self) -> bool {
        self is Eq || self is Ne
    }

    /// Whether two numbers pass it.
    pub(super) open spec fn orders(self, a: int, b: int) -> bool {
        match self {
            Compare::Eq => a == b,
            Compare::Ne => a != b,
            Compare::Lt => a < b,
            Compare::Le => a <= b,
            Compare::Gt => a > b,
            Compare::Ge => a >= b,
        }
    }
}

} // verus!
#[verus_verify]
impl Compare {
    /// The comparison a written sign makes.
    #[verus_spec(r =>
        ensures
            r.sign() == sign,
    )]
    pub(super) const fn read(sign: Sign) -> Self {
        match sign {
            Sign::Eq => Self::Eq,
            Sign::Ne => Self::Ne,
            Sign::Lt => Self::Lt,
            Sign::Le => Self::Le,
            Sign::Gt => Self::Gt,
            Sign::Ge => Self::Ge,
        }
    }

    /// The same comparison with its sides the other way round.
    #[verus_spec(r =>
        ensures
            forall|a: int, b: int| #[trigger] r.orders(a, b) == self.orders(b, a),
            r.sign() == turned_sign(self.sign()),
    )]
    pub(super) const fn swapped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            other => other,
        }
    }
}

verus! {

/// The sign that says the same with its sides the other way round.
pub open spec fn turned_sign(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        Sign::Eq => Sign::Eq,
        Sign::Ne => Sign::Ne,
    }
}

/// Whether two values can be compared the other way round: `b`, which a literal
/// gives, is no list, and where it is missing nor is `a`. A literal has a value
/// of its own.
pub open spec fn turns(a: Value, b: Value) -> bool {
    !(one(b) is List) && (!(one(b) is Missing) || !(one(a) is List))
}

/// Whether an option of a test is put under a key, or nothing is.
spec fn adds(of: formal::Json, key: Seq<char>, v: Option<formal::Json>, r: formal::Json) -> bool {
    match v {
        Some(v) => put_in(of, key, v, r),
        None => r == of,
    }
}

/// The operator a sign is written with.
spec fn operator(sign: Sign) -> means::Op {
    match sign {
        Sign::Eq | Sign::Ne => means::Op::Eq,
        Sign::Lt => means::Op::Lt,
        Sign::Le => means::Op::Le,
        Sign::Gt => means::Op::Gt,
        Sign::Ge => means::Op::Ge,
    }
}

/// The test that a comparison of two values is.
spec fn made_as(t: means::Test, e: Env, sign: Sign, case: words::Case, enums: bool, time: bool) -> bool {
    &&& t.op == operator(sign)
    &&& taken(e, t.case) == case
    &&& t.convert == if time {
        Some(means::Choice::Set(As::Time))
    } else {
        None::<means::Choice<As>>
    }
    &&& t.matches == means::Choice::Set(words::Quantor::Any)
    &&& t.elements == means::Choice::Set(words::Elements::Any)
    &&& t.negated == means::Choice::Set(sign is Ne)
    &&& t.missing == means::Choice::Set(
        if sign is Ne {
            Truth::True
        } else {
            Truth::False
        },
    )
    &&& t.both_missing == means::Choice::Set(
        if enums == !(sign is Ne) {
            Truth::True
        } else {
            Truth::False
        },
    )
}

/// The test that [`meaning::passes`] asks.
spec fn passing(
    op: means::Op,
    case: words::Case,
    v: Value,
    both: Truth,
    convert: Option<As>,
) -> means::Test {
    means::Test {
        test: means::Term::Const(v),
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(words::Quantor::Any),
        case: means::Choice::Set(case),
        convert: match convert {
            Some(a) => Some(means::Choice::Set(a)),
            None => None,
        },
        elements: means::Choice::Set(words::Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(both),
    }
}

/// A test is what its terms are worth.
pub(super) proof fn lemma_test_reads(w: World, t: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        gives(w, t.test, at, v),
        t.values.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> gives(w, #[trigger] t.values[i], at, values[i]),
    ensures
        tells(
            w,
            means::Predicate::Test(t),
            at,
            test(w.env, w.module.tokenizers, t, v, values) is True,
        ),
{
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (opentide_semantics::meaning::pred(
        w,
        means::Predicate::Test(t),
        here,
    ) matches Ok(u) && (u is True <==> test(w.env, w.module.tokenizers, t, v, values) is True)) by {
        lemma_pred(w, means::Predicate::Test(t), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, t.values[i], at, values[i]));
        }
        if let Ok(of) = each_fate(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, t.values[i], at, values[i]));
            }
            assert(of =~= values);
        }
    }
}

/// What one value says beside those a test is given.
spec fn beside(e: Env, own: Map<Text, Text>, t: means::Test, of: Seq<Value>) -> spec_fn(
    Value,
) -> Truth {
    |x: Value| some_true(of.map_values(|v: Value| compare(e, own, t, x, v)))
}

/// What a test of one value, or of each of a list's, says before what it gives
/// of the undecided.
spec fn outcome(e: Env, own: Map<Text, Text>, t: means::Test, x: Value, of: Seq<Value>) -> Truth {
    match x {
        Value::List(items) => if items.len() > 0 {
            some_true(items.map_values(beside(e, own, t, of)))
        } else {
            Truth::Unknown
        },
        _ => beside(e, own, t, of)(x),
    }
}

/// A test that asks whether any value meets any other, spelled out.
spec fn spelled(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    tested: Value,
    values: Seq<Value>,
) -> Truth {
    let x = one(tested);
    let of = compared_with(values, words::Elements::Any);
    if x is Missing && exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is Missing {
        taken(e, t.both_missing)
    } else {
        let out = outcome(e, own, t, x, of);
        if out is Unknown {
            taken(e, t.missing)
        } else if taken(e, t.negated) {
            opentide_semantics::truth::not(out)
        } else {
            out
        }
    }
}

proof fn lemma_spelled(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    tested: Value,
    values: Seq<Value>,
)
    requires
        t.matches == means::Choice::Set(words::Quantor::Any),
        t.elements == means::Choice::Set(words::Elements::Any),
    ensures
        test(e, own, t, tested, values) == spelled(e, own, t, tested, values),
{
    hide(compare);
    reveal(test);
    let of = compared_with(values, words::Elements::Any);
    let matching = |x: Value|
        {
            let each = of.map_values(|v: Value| compare(e, own, t, x, v));
            if taken(e, t.matches) is Any {
                some_true(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert(matching =~= beside(e, own, t, of));
}

/// Nothing is decided of what is missing.
proof fn lemma_compare_missing(e: Env, own: Map<Text, Text>, t: means::Test, y: Value)
    ensures
        compare(e, own, t, Value::Missing, y) is Unknown,
{
}

/// Where one value says the same beside each, so does the test's outcome.
proof fn lemma_outcome_same(
    e: Env,
    own: Map<Text, Text>,
    other: Map<Text, Text>,
    t: means::Test,
    p: means::Test,
    x: Value,
    of: Seq<Value>,
)
    requires
        forall|a: Value, b: Value| #[trigger] compare(e, own, t, a, b) == compare(e, other, p, a, b),
    ensures
        outcome(e, own, t, x, of) == outcome(e, other, p, x, of),
{
    hide(compare);
    let mine = beside(e, own, t, of);
    let theirs = beside(e, other, p, of);
    assert forall|a: Value| #[trigger] mine(a) == theirs(a) by {
        assert(of.map_values(|v: Value| compare(e, own, t, a, v)) =~= of.map_values(
            |v: Value| compare(e, other, p, a, v),
        ));
    }
    assert(mine =~= theirs);
}

/// An equality or an order is the same whatever test asks it, and no
/// tokenizer is asked.
proof fn lemma_compare_same(
    e: Env,
    own: Map<Text, Text>,
    other: Map<Text, Text>,
    t: means::Test,
    p: means::Test,
    x: Value,
    y: Value,
)
    requires
        t.op == p.op,
        t.op is Eq || t.op is Lt || t.op is Le || t.op is Gt || t.op is Ge,
        taken(e, t.case) == taken(e, p.case),
        taken_if(e, t.convert) == taken_if(e, p.convert),
    ensures
        compare(e, own, t, x, y) == compare(e, other, p, x, y),
{
}

/// One value beside another is the other beside the one, the order turned.
proof fn lemma_compare_turned(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    m: means::Test,
    x: Value,
    y: Value,
)
    requires
        p.op is Eq && m.op is Eq || p.op is Lt && m.op is Gt || p.op is Gt && m.op is Lt || p.op is Le
            && m.op is Ge || p.op is Ge && m.op is Le,
        taken(e, p.case) == taken(e, m.case),
        taken_if(e, p.convert) == taken_if(e, m.convert),
        taken_if(e, p.convert) is None || taken_if(e, p.convert) == Some(As::Time),
    ensures
        compare(e, own, m, y, x) == compare(e, own, p, x, y),
{
    let case = taken(e, p.case);
    let to = taken_if(e, p.convert);
    assert(opentide_semantics::test::conversion(p.op, to) == to);
    assert(opentide_semantics::test::conversion(m.op, to) == to);
    match opentide_semantics::test::converted(to, one(x), one(y)) {
        Some((s, r)) => {
            assert(opentide_semantics::test::converted(to, one(y), one(x)) == Some((r, s)));
            lemma_keys_turned(
                opentide_semantics::value::key(opentide_semantics::test::folded(case, s)),
                opentide_semantics::value::key(opentide_semantics::test::folded(case, r)),
            );
        },
        None => {
            assert(opentide_semantics::test::converted(to, one(y), one(x)) is None);
        },
    }
}

/// The test made is true just where [`meaning::compared`] holds. An order has
/// its case only where letters are compared as they are.
proof fn lemma_made_as(
    q: meaning::Asked,
    t: means::Test,
    sign: Sign,
    case: words::Case,
    a: Value,
    b: Value,
    enums: bool,
    time: bool,
)
    requires
        made_as(t, q.world.env, sign, case, enums, time),
        !(sign is Eq || sign is Ne) ==> case == words::Case::Exact && !enums,
    ensures
        (test(q.world.env, q.world.module.tokenizers, t, a, seq![b]) is True) == meaning::compared(
            q,
            sign,
            case,
            a,
            b,
            enums,
            time,
        ),
{
    hide(compare);
    let e = q.world.env;
    let own = q.world.module.tokenizers;
    let none = Map::<Text, Text>::empty();
    let both = if enums {
        Truth::True
    } else {
        Truth::False
    };
    let convert = if time {
        Some(As::Time)
    } else {
        None
    };
    let p = passing(
        operator(sign),
        case,
        a,
        if sign is Eq || sign is Ne {
            both
        } else {
            Truth::False
        },
        convert,
    );
    assert(taken_if(e, t.convert) == taken_if(e, p.convert));
    assert forall|x: Value, y: Value| #[trigger]
        compare(e, own, t, x, y) == compare(e, none, p, x, y) by {
        lemma_compare_same(e, own, none, t, p, x, y);
    }
    lemma_outcome_same(e, own, none, t, p, one(a), compared_with(seq![b], words::Elements::Any));
    lemma_spelled(e, own, t, a, seq![b]);
    lemma_spelled(e, none, p, a, seq![b]);
}

/// Texts compare the other way round the other way round.
proof fn lemma_texts_turned(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turned(a.skip(1), b.skip(1));
    }
}

/// And so do any two keys.
proof fn lemma_keys_turned(a: Key, b: Key)
    ensures
        keys(b, a) == turned(keys(a, b)),
    decreases a, 1nat, 0int,
{
    match (a, b) {
        (Key::Str(x), Key::Str(y)) => lemma_texts_turned(x, y),
        (Key::List(_), Key::List(_)) => lemma_lists_turned(a, b, 0),
        (Key::Map(_), Key::Map(_)) => lemma_maps_turned(a, b, 0),
        _ => {},
    }
}

proof fn lemma_lists_turned(a: Key, b: Key, i: nat)
    requires
        a is List,
        b is List,
    ensures
        key_lists(b, a->List_0, i) == turned(key_lists(a, b->List_0, i)),
    decreases a, 0nat, a->List_0.len() - i,
{
    let (x, y) = (a->List_0, b->List_0);
    if i < x.len() && i < y.len() {
        lemma_keys_turned(x[i as int], y[i as int]);
        lemma_lists_turned(a, b, i + 1);
    }
}

proof fn lemma_maps_turned(a: Key, b: Key, i: nat)
    requires
        a is Map,
        b is Map,
    ensures
        key_maps(b, a->Map_0, i) == turned(key_maps(a, b->Map_0, i)),
    decreases a, 0nat, a->Map_0.len() - i,
{
    let (x, y) = (a->Map_0, b->Map_0);
    if i < x.len() && i < y.len() {
        lemma_texts_turned(x[i as int].0, y[i as int].0);
        lemma_keys_turned(x[i as int].1, y[i as int].1);
        lemma_maps_turned(a, b, i + 1);
    }
}

/// A test of `v` with `b` is one of `b` with `v`, its order turned.
proof fn lemma_passes_turned(
    q: meaning::Asked,
    sign: Sign,
    case: words::Case,
    v: Value,
    b: Value,
    both: Truth,
    convert: Option<As>,
)
    requires
        turns(v, b),
        convert is None || convert == Some(As::Time),
    ensures
        meaning::passes(q, operator(sign), case, v, b, both, convert) == meaning::passes(
            q,
            operator(turned_sign(sign)),
            case,
            b,
            v,
            both,
            convert,
        ),
{
    hide(compare);
    reveal_with_fuel(Seq::flatten, 2);
    let e = q.world.env;
    let none = Map::<Text, Text>::empty();
    let p = passing(operator(sign), case, v, both, convert);
    let m = passing(operator(turned_sign(sign)), case, b, both, convert);
    let (x, y) = (one(v), one(b));
    opentide_semantics::value::lemma_one_is_settled(v);
    opentide_semantics::value::lemma_one_is_settled(b);
    assert forall|t: Value, u: Value| #[trigger]
        compare(e, none, m, u, t) == compare(e, none, p, t, u) by {
        lemma_compare_turned(e, none, p, m, t, u);
    }
    let of_y = compared_with(seq![b], words::Elements::Any);
    let of_x = compared_with(seq![v], words::Elements::Any);
    assert(of_y =~= seq![y]) by {
        assert(seq![b].len() == 1);
    }
    let items = match x {
        Value::List(items) => if items.len() == 0 {
            seq![Value::Missing]
        } else {
            items
        },
        _ => seq![x],
    };
    assert(of_x =~= items) by {
        assert(seq![v].len() == 1);
    }
    let matching = beside(e, none, p, of_y);
    assert forall|t: Value| #[trigger] matching(t) == compare(e, none, p, t, y) by {
        let each = of_y.map_values(|u: Value| compare(e, none, p, t, u));
        assert(each =~= seq![compare(e, none, p, t, y)]);
        assert(each.contains(each[0]));
    }
    let side = of_x.map_values(|u: Value| compare(e, none, m, y, u));
    assert(side =~= items.map_values(|t: Value| compare(e, none, p, t, y)));
    assert(beside(e, none, m, of_x)(y) == some_true(side));
    assert(outcome(e, none, m, y, of_x) == some_true(side));
    assert(outcome(e, none, p, x, of_y) == some_true(side)) by {
        match x {
            Value::List(of) => {
                if of.len() > 0 {
                    assert(of.map_values(matching) =~= side);
                } else {
                    lemma_compare_missing(e, none, p, y);
                    assert(side =~= seq![Truth::Unknown]);
                    assert(side.contains(side[0]));
                }
            },
            _ => {
                assert(side =~= seq![compare(e, none, p, x, y)]);
                assert(side.contains(side[0]));
            },
        }
    }
    assert((x is Missing && exists|i: int| 0 <= i < of_y.len() && (#[trigger] of_y[i]) is Missing)
        == (y is Missing && exists|i: int| 0 <= i < of_x.len() && (#[trigger] of_x[i]) is Missing)) by {
        if x is Missing && y is Missing {
            assert(of_y[0] is Missing);
            assert(of_x[0] is Missing);
        }
    }
    lemma_spelled(e, none, p, v, seq![b]);
    lemma_spelled(e, none, m, b, seq![v]);
}

/// A comparison is the same with its sides and its sign turned.
pub(super) proof fn lemma_compared_turned(
    q: meaning::Asked,
    sign: Sign,
    case: words::Case,
    a: Value,
    b: Value,
    enums: bool,
    time: bool,
)
    requires
        turns(a, b),
    ensures
        meaning::compared(q, sign, case, a, b, enums, time) == meaning::compared(
            q,
            turned_sign(sign),
            case,
            b,
            a,
            enums,
            time,
        ),
{
    let both = if enums {
        Truth::True
    } else {
        Truth::False
    };
    let convert = if time {
        Some(As::Time)
    } else {
        None
    };
    if sign is Eq || sign is Ne {
        lemma_passes_turned(q, Sign::Eq, case, a, b, both, convert);
    } else {
        lemma_passes_turned(q, sign, case, a, b, Truth::False, convert);
    }
}

/// What a comparison's test is read as, from how it was made.
proof fn lemma_read_made(
    parts: Seq<formal::Json>,
    of: Term,
    op: Op,
    values: Seq<Term>,
    negated: bool,
    enums: bool,
    time: bool,
    p: means::Predicate,
)
    requires
        parts.len() == 4,
        compares(
            parts[0],
            of.formal(),
            op,
            each(values),
            if negated {
                Truth::True.formal()
            } else {
                Truth::False.formal()
            },
        ),
        adds(
            parts[0],
            "both_missing"@,
            if enums {
                Some(
                    if negated {
                        Truth::False.formal()
                    } else {
                        Truth::True.formal()
                    },
                )
            } else {
                None
            },
            parts[1],
        ),
        adds(
            parts[1],
            "as"@,
            if time {
                Some(As::Time.formal())
            } else {
                None
            },
            parts[2],
        ),
        adds(
            parts[2],
            "negated"@,
            if negated {
                Some(formal::Json::Bool(true))
            } else {
                None
            },
            parts[3],
        ),
        says(parts[3], p),
    ensures
        p matches means::Predicate::Test(t) && says_term(of.formal(), t.test) && op_says(op, t.op)
            && case_says(op, t.case) && t.values.len() == values.len() && (forall|i: int|
            0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), t.values[i]))
            && t.matches == means::Choice::Set(words::Quantor::Any) && t.elements
            == means::Choice::Set(words::Elements::Any) && t.convert == (if time {
            Some(means::Choice::Set(As::Time))
        } else {
            None::<means::Choice<As>>
        }) && t.negated == means::Choice::Set(negated) && t.missing == means::Choice::Set(
            if negated {
                Truth::True
            } else {
                Truth::False
            },
        ) && t.both_missing == means::Choice::Set(
            if enums == !negated {
                Truth::True
            } else {
                Truth::False
            },
        ),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let (first, last) = (parts[0], parts[3]);
    let missing = if negated {
        Truth::True.formal()
    } else {
        Truth::False.formal()
    };
    Truth::True.lemma_reads();
    Truth::False.lemma_reads();
    As::Time.lemma_reads();
    lemma_plain_options(first, of.formal(), op, each(values), missing);
    assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(last, k) == get(
        first,
        k,
    ) by {
        assert(get(parts[1], k) == get(first, k));
        assert(get(parts[2], k) == get(parts[1], k));
    }
    lemma_test(first, last, of.formal(), op, each(values), missing, p);
    assert(get(last, "match"@) is None);
    assert(get(last, "elements"@) is None);
    let yes = formal::Json::Bool(true);
    assert(true.word() == opentide_semantics::json::value_of(yes));
    assert forall|b: bool| #[trigger]
        b.word() == opentide_semantics::json::value_of(yes) implies b by {}
    assert(form::word_of::<bool>(yes) == Some(true));
    assert(form::option::<bool>(yes) == Some(means::Choice::Set(true)));
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        t.values[i],
    ) by {
        assert(each(values)->List_0[i] == values[i].formal());
    }
}

/// The operator that a comparison is written with.
spec fn written_op(sign: Sign, case: Option<Choice<Case>>) -> Op {
    match sign {
        Sign::Eq | Sign::Ne => Op::Eq(case),
        Sign::Lt => Op::Lt,
        Sign::Le => Op::Le,
        Sign::Gt => Op::Gt,
        Sign::Ge => Op::Ge,
    }
}

/// The predicate made is true just where [`meaning::compared`] holds.
proof fn lemma_made_tells(
    q: meaning::Asked,
    at: Scope,
    made: Predicate,
    parts: Seq<formal::Json>,
    of: Term,
    against: Term,
    sign: Sign,
    between: Option<Choice<Case>>,
    enums: bool,
    time: bool,
    a: Value,
    b: Value,
    c: words::Case,
)
    requires
        parts.len() == 4,
        parts[3] == made.formal(),
        compares(
            parts[0],
            of.formal(),
            written_op(sign, between),
            each(seq![against]),
            if sign is Ne {
                Truth::True.formal()
            } else {
                Truth::False.formal()
            },
        ),
        adds(
            parts[0],
            "both_missing"@,
            if enums {
                Some(
                    if sign is Ne {
                        Truth::False.formal()
                    } else {
                        Truth::True.formal()
                    },
                )
            } else {
                None
            },
            parts[1],
        ),
        adds(
            parts[1],
            "as"@,
            if time {
                Some(As::Time.formal())
            } else {
                None
            },
            parts[2],
        ),
        adds(
            parts[2],
            "negated"@,
            if sign is Ne {
                Some(formal::Json::Bool(true))
            } else {
                None
            },
            parts[3],
        ),
        worth(q.world, of, at, a),
        worth(q.world, against, at, b),
        sign is Eq || sign is Ne ==> reads_case(case_json(between), q.world.env, c),
        !(sign is Eq || sign is Ne) ==> c == words::Case::Exact && !enums,
    ensures
        true_when(q.world, made, at, meaning::compared(q, sign, c, a, b, enums, time)),
{
    let w = q.world;
    let holds = meaning::compared(q, sign, c, a, b, enums, time);
    assert forall|p: means::Predicate| #[trigger] says(made.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_read_made(
            parts,
            of,
            written_op(sign, between),
            seq![against],
            sign is Ne,
            enums,
            time,
            p,
        );
        let t = p->Test_0;
        assert(seq![against][0] == against);
        assert(says_term(against.formal(), t.values[0]));
        assert(gives(w, t.test, at, a));
        assert(t.values.len() == 1);
        assert forall|i: int| 0 <= i < 1 implies gives(w, #[trigger] t.values[i], at, seq![b][i]) by {}
        lemma_test_reads(w, t, at, a, seq![b]);
        assert(taken(w.env, t.case) == c) by {
            if !(sign is Eq || sign is Ne) {
                assert(t.case == means::Choice::Set(words::Case::Exact));
            }
        }
        assert(t.op == operator(sign));
        assert(made_as(t, w.env, sign, c, enums, time));
        lemma_made_as(q, t, sign, c, a, b, enums, time);
    }
}

} // verus!

/// The test that a comparison of two terms is. `op` is the sign the query
/// writes, and `turned` whether the sides stand the other way round, so that
/// `left` is what it writes on the right. `case` is the case between the two,
/// which an order has none of. Two absent `enums` are the same value, and `time`
/// reads both sides as times.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, a: Value, b: Value, c: words::Case|
            #![trigger worth(q.world, left, at, a), worth(q.world, right, at, b), reads_case(case_json(case), q.world.env, c)]
            op.equality() && worth(q.world, left, at, a) && worth(q.world, right, at, b)
                && reads_case(case_json(case), q.world.env, c) && (turned ==> turns(a, b))
                ==> true_when(
                q.world,
                r,
                at,
                meaning::compared(q, op.sign(), c, if turned { b } else { a }, if turned { a } else { b }, enums, time),
            ),
        forall|q: meaning::Asked, at: Scope, a: Value, b: Value|
            #![trigger worth(q.world, left, at, a), worth(q.world, right, at, b)]
            !op.equality() && !enums && worth(q.world, left, at, a) && worth(q.world, right, at, b)
                && (turned ==> turns(a, b)) ==> true_when(
                q.world,
                r,
                at,
                meaning::compared(q, op.sign(), words::Case::Exact, if turned { b } else { a }, if turned { a } else { b }, false, time),
            ),
)]
pub(super) fn compared_terms(
    op: Compare,
    turned: bool,
    case: Option<Choice<Case>>,
    left: Term,
    right: Term,
    enums: bool,
    time: bool,
) -> Predicate {
    proof_decl! {
        let ghost (of, against, between) = (left, right, case);
    }
    let now = if turned { op.swapped() } else { op };
    let negated = matches!(now, Compare::Ne);
    let test = match now {
        Compare::Eq | Compare::Ne => Op::Eq(case),
        Compare::Lt => Op::Lt,
        Compare::Le => Op::Le,
        Compare::Gt => Op::Gt,
        Compare::Ge => Op::Ge,
    };
    proof_decl! { let ghost asked = test; }
    // What is still missing here is a zero value without a name, which is no
    // other value.
    let missing = if negated { Truth::True } else { Truth::False };
    let values = vec![right];
    proof_decl! { let ghost given = values@; }
    let mut made = Predicate::test(left, test, values, missing);
    proof_decl! { let ghost first = made.formal(); }
    if enums {
        made = made.both_missing(if negated { Truth::False } else { Truth::True });
    }
    proof_decl! { let ghost second = made.formal(); }
    if time {
        made = made.converted(As::Time);
    }
    proof_decl! { let ghost third = made.formal(); }
    if negated {
        made = made.negated();
    }
    proof! {
        let parts = seq![first, second, third, made.formal()];
        let sign = now.sign();
        assert(sign == (if turned { turned_sign(op.sign()) } else { op.sign() }));
        assert(given =~= seq![against]);
        assert(asked == written_op(sign, between));
        assert(negated == (sign is Ne));
        assert forall|q: meaning::Asked, at: Scope, a: Value, b: Value, c: words::Case|
            #![trigger worth(q.world, of, at, a), worth(q.world, against, at, b), reads_case(case_json(between), q.world.env, c)]
            op.equality() && worth(q.world, of, at, a) && worth(q.world, against, at, b)
                && reads_case(case_json(between), q.world.env, c) && (turned ==> turns(a, b))
                implies true_when(
                q.world,
                made,
                at,
                meaning::compared(q, op.sign(), c, if turned { b } else { a }, if turned { a } else { b }, enums, time),
            ) by {
            lemma_made_tells(q, at, made, parts, of, against, sign, between, enums, time, a, b, c);
            if turned {
                lemma_compared_turned(q, sign, c, a, b, enums, time);
                assert(turned_sign(sign) == op.sign());
            }
        }
        assert forall|q: meaning::Asked, at: Scope, a: Value, b: Value|
            #![trigger worth(q.world, of, at, a), worth(q.world, against, at, b)]
            !op.equality() && !enums && worth(q.world, of, at, a) && worth(q.world, against, at, b)
                && (turned ==> turns(a, b)) implies true_when(
                q.world,
                made,
                at,
                meaning::compared(q, op.sign(), words::Case::Exact, if turned { b } else { a }, if turned { a } else { b }, false, time),
            ) by {
            lemma_made_tells(q, at, made, parts, of, against, sign, between, false, time, a, b, words::Case::Exact);
            if turned {
                lemma_compared_turned(q, sign, words::Case::Exact, a, b, false, time);
                assert(turned_sign(sign) == op.sign());
            }
        }
    }
    made
}

/// A text where the query writes it.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value| v == Value::Str(text@)
            ==> #[trigger] worth(w, r, here, v),
)]
fn written_text(text: &str, place: ByteSpan, via: &[Via]) -> Term {
    let made = Term::text(text);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(place, via);
    proof! {
        assert forall|w: World, here: Scope, v: Value| v == Value::Str(text@)
            implies #[trigger] worth(w, r, here, v) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, v) by {
                lemma_dressed_term(r.formal(), bare, x);
                lemma_plain_gives(w, x, here, v);
            }
        }
    }
    r
}

/// The text of a string literal: where it has an escape that no page has, one
/// of its two readings.
#[verus_spec(r =>
    ensures
        1 <= readings@.len() <= 2 && why.name() == "yaral:string_escape"@ ==> forall|w: World, here: Scope, v: Value|
            v == Value::Str(meaning::reading(w.env, readings@))
                ==> #[trigger] worth(w, r, here, v),
)]
pub(super) fn text_term(readings: &[String], why: &Unknown, place: ByteSpan, via: &[Via]) -> Term {
    if readings.len() == 2 {
        let short = written_text(readings[0].as_str(), place, via);
        let long = written_text(readings[1].as_str(), place, via);
        proof_decl! { let ghost (one, other) = (short, long); }
        let made = Term::open(why, short, long);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(place, via);
        proof! {
            if why.name() == "yaral:string_escape"@ {
                assert forall|w: World, here: Scope, v: Value|
                    v == Value::Str(meaning::reading(w.env, readings@))
                        implies #[trigger] worth(w, r, here, v) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, v) by {
                        lemma_dressed_term(r.formal(), bare, x);
                        let open = x->Open_0;
                        let of = open.candidates->0;
                        if second(w.env, open.id) {
                            assert(worth(w, other, here, v));
                            assert(gives(w, of[1], here, v));
                        } else {
                            assert(worth(w, one, here, v));
                            assert(gives(w, of[0], here, v));
                        }
                        lemma_open_term_taken(w, open, here, v);
                    }
                }
            }
        }
        r
    } else if readings.len() == 1 {
        written_text(readings[0].as_str(), place, via)
    } else {
        written_text("", place, via)
    }
}

/// The test of a `/regex/`, which matches anywhere in the value. `missing` is
/// what it gives of a missing value, negated or not.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, v: Value, of_text: Text, c: words::Case|
            #![trigger worth(q.world, of, at, v), worth(q.world, pattern, at, Value::Str(of_text)), reads_case(Some(case.formal()), q.world.env, c)]
            worth(q.world, of, at, v) && worth(q.world, pattern, at, Value::Str(of_text))
                && reads_case(Some(case.formal()), q.world.env, c) ==> {
                &&& missing == Truth::False ==> true_when(
                    q.world,
                    r,
                    at,
                    meaning::passes(q, meaning::regex(), c, v, Value::Str(of_text), Truth::False, None),
                )
                &&& missing == Truth::True ==> forall|n: Predicate|
                    put_in(r.formal(), "negated"@, formal::Json::Bool(true), #[trigger] n.formal())
                        ==> true_when(
                        q.world,
                        n,
                        at,
                        !meaning::passes(q, meaning::regex(), c, v, Value::Str(of_text), Truth::False, None),
                    )
            },
)]
pub(super) fn regexed(of: Term, case: Choice<Case>, pattern: Term, missing: Truth) -> Predicate {
    proof_decl! { let ghost (tested, against, folding) = (of, pattern, case); }
    let test = Op::Regex(case, Dialect::Re2, "", Span::Part);
    proof_decl! { let ghost asked = test; }
    let values = vec![pattern];
    proof_decl! { let ghost given = values@; }
    let r = Predicate::test(of, test, values, missing);
    proof! {
        reveal_strlit("");
        assert(given =~= seq![against]);
        assert forall|q: meaning::Asked, at: Scope, v: Value, of_text: Text, c: words::Case|
            #![trigger worth(q.world, tested, at, v), worth(q.world, against, at, Value::Str(of_text)), reads_case(Some(folding.formal()), q.world.env, c)]
            worth(q.world, tested, at, v) && worth(q.world, against, at, Value::Str(of_text))
                && reads_case(Some(folding.formal()), q.world.env, c) implies {
                &&& missing == Truth::False ==> true_when(
                    q.world,
                    r,
                    at,
                    meaning::passes(q, meaning::regex(), c, v, Value::Str(of_text), Truth::False, None),
                )
                &&& missing == Truth::True ==> forall|n: Predicate|
                    put_in(r.formal(), "negated"@, formal::Json::Bool(true), #[trigger] n.formal())
                        ==> true_when(
                        q.world,
                        n,
                        at,
                        !meaning::passes(q, meaning::regex(), c, v, Value::Str(of_text), Truth::False, None),
                    )
            } by {
            let w = q.world;
            let found = meaning::passes(q, meaning::regex(), c, v, Value::Str(of_text), Truth::False, None);
            if missing == Truth::False {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, found) by {
                    lemma_read_regex(r.formal(), r.formal(), tested, asked, folding, against, missing, false, p);
                    let t = p->Test_0;
                    assert(gives(w, t.test, at, v));
                    assert forall|i: int| 0 <= i < 1 implies gives(w, #[trigger] t.values[i], at, seq![Value::Str(of_text)][i]) by {
                        assert(says_term(against.formal(), t.values[0]));
                    }
                    lemma_test_reads(w, t, at, v, seq![Value::Str(of_text)]);
                    lemma_regex_passes(q, t, c, v, of_text, false);
                }
            }
            if missing == Truth::True {
                assert forall|n: Predicate|
                    put_in(r.formal(), "negated"@, formal::Json::Bool(true), #[trigger] n.formal())
                        implies true_when(w, n, at, !found) by {
                    assert forall|p: means::Predicate| #[trigger] says(n.formal(), p) implies tells(w, p, at, !found) by {
                        lemma_read_regex(r.formal(), n.formal(), tested, asked, folding, against, missing, true, p);
                        let t = p->Test_0;
                        assert(gives(w, t.test, at, v));
                        assert forall|i: int| 0 <= i < 1 implies gives(w, #[trigger] t.values[i], at, seq![Value::Str(of_text)][i]) by {
                            assert(says_term(against.formal(), t.values[0]));
                        }
                        lemma_test_reads(w, t, at, v, seq![Value::Str(of_text)]);
                        lemma_regex_passes(q, t, c, v, of_text, true);
                    }
                }
            }
        }
    }
    r
}

/// `v = /pattern/`, and, negated, `v != /pattern/`, which holds where the value
/// is missing.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, v: Value|
            q.search == search && #[trigger] worth(q.world, of, at, v) ==> true_when(
                q.world,
                r,
                at,
                if negated {
                    !meaning::matches_pattern(q, v, pattern@, nocase)
                } else {
                    meaning::matches_pattern(q, v, pattern@, nocase)
                },
            ),
)]
fn matched(
    search: bool,
    of: Term,
    pattern: &str,
    nocase: bool,
    negated: bool,
    place: ByteSpan,
    via: &[Via],
) -> Predicate {
    proof_decl! { let ghost tested = of; }
    let (text, case) = pattern_case(search, pattern, nocase);
    proof_decl! { let ghost folding = case; }
    let written = written_text(text, place, via);
    proof_decl! { let ghost against = written; }
    let missing = if negated { Truth::True } else { Truth::False };
    let test = regexed(of, case, written, missing);
    proof_decl! { let ghost first = test; }
    let r = if negated { test.negated() } else { test };
    proof! {
        assert forall|q: meaning::Asked, at: Scope, v: Value|
            q.search == search && #[trigger] worth(q.world, tested, at, v) implies true_when(
                q.world,
                r,
                at,
                if negated {
                    !meaning::matches_pattern(q, v, pattern@, nocase)
                } else {
                    meaning::matches_pattern(q, v, pattern@, nocase)
                },
            ) by {
            let said = meaning::cased_pattern(q, pattern@, nocase);
            assert(said.0 == text@);
            assert(reads_case(Some(folding.formal()), q.world.env, said.1));
            assert(worth(q.world, against, at, Value::Str(said.0)));
        }
    }
    r
}

verus! {

/// What the test of a `/regex/` is read as, negated or not.
proof fn lemma_read_regex(
    first: formal::Json,
    j: formal::Json,
    of: Term,
    op: Op,
    case: Choice<Case>,
    pattern: Term,
    missing: Truth,
    negated: bool,
    p: means::Predicate,
)
    requires
        op matches Op::Regex(c, dialect, flags, span) && c == case && dialect == Dialect::Re2
            && flags@.len() == 0 && span == Span::Part,
        compares(first, of.formal(), op, each(seq![pattern]), missing.formal()),
        negated ==> put_in(first, "negated"@, formal::Json::Bool(true), j),
        !negated ==> j == first,
        says(j, p),
    ensures
        p matches means::Predicate::Test(t) && says_term(of.formal(), t.test) && t.op
            == meaning::regex() && case_says(op, t.case) && t.values.len() == 1 && says_term(
            pattern.formal(),
            t.values[0],
        ) && t.matches == means::Choice::Set(words::Quantor::Any) && t.elements
            == means::Choice::Set(words::Elements::Any) && t.convert is None && t.negated
            == means::Choice::Set(negated) && t.missing == means::Choice::Set(missing)
            && t.both_missing == means::Choice::Set(missing),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    missing.lemma_reads();
    Dialect::Re2.lemma_reads();
    Span::Part.lemma_reads();
    lemma_plain_options(first, of.formal(), op, each(seq![pattern]), missing.formal());
    assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
        first,
        k,
    ) by {}
    lemma_test(first, j, of.formal(), op, each(seq![pattern]), missing.formal(), p);
    assert(get(j, "match"@) is None);
    assert(get(j, "elements"@) is None);
    assert(get(j, "as"@) is None);
    assert(get(j, "both_missing"@) is None);
    if negated {
        lemma_true_reads();
    } else {
        assert(get(j, "negated"@) is None);
    }
    let t = p->Test_0;
    assert(each(seq![pattern])->List_0[0] == pattern.formal());
    assert(t.op matches means::Op::Regex(_, flags, _) && flags =~= Seq::<char>::empty());
}

/// An option that is written `true` is that.
proof fn lemma_true_reads()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    let yes = formal::Json::Bool(true);
    assert(true.word() == opentide_semantics::json::value_of(yes));
    assert forall|b: bool| #[trigger]
        b.word() == opentide_semantics::json::value_of(yes) implies b by {}
    assert(form::word_of::<bool>(yes) == Some(true));
}

/// The test of a `/regex/` is true where [`meaning::passes`] is, and negated
/// where it is not.
proof fn lemma_regex_passes(
    q: meaning::Asked,
    t: means::Test,
    case: words::Case,
    v: Value,
    pattern: Text,
    negated: bool,
)
    requires
        t.op == meaning::regex(),
        taken(q.world.env, t.case) == case,
        t.matches == means::Choice::Set(words::Quantor::Any),
        t.elements == means::Choice::Set(words::Elements::Any),
        t.convert is None,
        t.negated == means::Choice::Set(negated),
        t.missing == means::Choice::Set(
            if negated {
                Truth::True
            } else {
                Truth::False
            },
        ),
        t.both_missing == t.missing,
    ensures
        (test(q.world.env, q.world.module.tokenizers, t, v, seq![Value::Str(pattern)]) is True) == (
        if negated {
            !meaning::passes(
                q,
                meaning::regex(),
                case,
                v,
                Value::Str(pattern),
                Truth::False,
                None,
            )
        } else {
            meaning::passes(q, meaning::regex(), case, v, Value::Str(pattern), Truth::False, None)
        }),
{
    hide(compare);
    reveal_with_fuel(Seq::flatten, 2);
    let e = q.world.env;
    let own = q.world.module.tokenizers;
    let none = Map::<Text, Text>::empty();
    let p = passing(meaning::regex(), case, v, Truth::False, None);
    let given = seq![Value::Str(pattern)];
    assert forall|x: Value, y: Value| #[trigger]
        compare(e, own, t, x, y) == compare(e, none, p, x, y) by {
        lemma_compare_regex(e, own, none, t, p, x, y);
    }
    let of = compared_with(given, words::Elements::Any);
    assert(of =~= seq![Value::Str(pattern)]) by {
        assert(given.len() == 1);
    }
    lemma_outcome_same(e, own, none, t, p, one(v), of);
    lemma_spelled(e, own, t, v, given);
    lemma_spelled(e, none, p, v, given);
}

/// No tokenizer is asked by a regular expression.
proof fn lemma_compare_regex(
    e: Env,
    own: Map<Text, Text>,
    other: Map<Text, Text>,
    t: means::Test,
    p: means::Test,
    x: Value,
    y: Value,
)
    requires
        t.op == p.op,
        t.op is Regex,
        taken(e, t.case) == taken(e, p.case),
        taken_if(e, t.convert) == taken_if(e, p.convert),
    ensures
        compare(e, own, t, x, y) == compare(e, other, p, x, y),
{
    reveal(on_texts);
}

} // verus!

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    pub(super) fn comparison(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.comparison_of(expr, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn within_list(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.within_of(expr, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn call_truth(&mut self, expr: &Part, of: &Call, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.call_truth_of(expr, of, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn comparison_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::Compare(left, sign, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (mut left, mut right): (&Part, &Part) = (left, right);
        let op = Compare::read(*sign);
        let nocase = *nocase;
        if let Some(pattern) = regex_literal(right).or_else(|| regex_literal(left)) {
            let other = if regex_literal(right).is_some() {
                left
            } else {
                right
            };
            if !matches!(op, Compare::Eq | Compare::Ne) {
                return self.boxed_truth(expr, ctx);
            }
            let other = self.value(other, ctx, depth + 1);
            let (place, via) = (self.session.place(at), self.session.via());
            let negated = op == Compare::Ne;
            return matched(self.search, other, pattern, nocase, negated, place, via);
        }
        if let Some(found) = self.grouped(left, right, op, nocase, ctx, at) {
            return found;
        }
        let turned = is_literal(left) && !is_literal(right);
        if turned {
            std::mem::swap(&mut left, &mut right);
        }
        let textual = string_of(right).is_some();
        let bounds_a_window = matches!(left.is, Kind::Bound(_));
        let enums = [left, right].map(|side| matches!(self.typed(side), Typed::Enum(_)));
        if enums.contains(&true) && !matches!(op, Compare::Eq | Compare::Ne) {
            // They compare by the numbers of the values, which the catalogue
            // does not have.
            return self.boxed_as(expr, "yaral.enum_order", ctx);
        }
        let case = self.case_between(nocase, left, right);
        let left = self.value(left, ctx, depth + 1);
        let right = self.value(right, ctx, depth + 1);
        // The page compares the bounds of a window with a timestamp's text.
        let time = bounds_a_window && textual;
        compared_terms(op, turned, case, left, right, enums == [true, true], time)
    }

    /// A regular expression test. A leading `(?i)` is its case. `missing` is
    /// what it gives of a missing value, negated or not.
    pub(super) fn pattern(
        &mut self,
        of: Term,
        readings: &[String],
        nocase: bool,
        at: ByteSpan,
        missing: Truth,
    ) -> Predicate {
        // The readings of a text have the same letters.
        let first = readings.first().map_or("", String::as_str);
        let (_, case) = self.case_of_pattern(first, nocase);
        let texts: Vec<String> = readings
            .iter()
            .map(|text| self.case_of_pattern(text, nocase).0.to_owned())
            .collect();
        let pattern = self.text_of(&texts, at);
        regexed(of, case, pattern, missing)
    }

    /// A text, which is one of two where the literal has an unknown escape.
    pub(super) fn text_of(&self, readings: &[String], at: ByteSpan) -> Term {
        let why = unknown("string_escape");
        text_term(readings, &why, self.session.place(at), self.session.via())
    }

    /// A grouped field of Search (`ip = "1.2.3.4"`): any of its fields. Only
    /// `=` and `!=` with a text that is not empty, the group on the left.
    // unproved(pending #5246)
    pub(super) fn grouped(
        &mut self,
        left: &Part,
        right: &Part,
        op: Compare,
        nocase: bool,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Option<Predicate> {
        if !self.search {
            return None;
        }
        let Kind::Word(name) = &left.is else {
            return None;
        };
        let fields = grouped_fields(name)?;
        // What an empty text finds in a group is on no page, so it is compared
        // as any word that stands alone is: with a box.
        let value = string_of(right).filter(|text| !text.is_empty())?;
        let negated = match op {
            Compare::Eq => false,
            Compare::Ne => true,
            _ => return None,
        };
        let input = self.input_named("")?;
        let place = self.session.place(at);
        let mut tests = Vec::new();
        for field in fields {
            let raw: Vec<Raw> = field.split('.').map(|n| Raw::Name(n.to_owned())).collect();
            let path = fields::walk(fields::Root::Event, &raw);
            let column = if path
                .steps
                .iter()
                .any(|s| matches!(s, fields::Step::Field { repeated: true, .. }))
            {
                let made = self.inputs[input].quantified(self.profile, &path, place);
                let mut body = Predicate::test(
                    made.leaf,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]);
                for (list_term, element) in made.levels.into_iter().rev() {
                    body = Predicate::some(list_term, &element, body).at(place, &[]);
                }
                tests.push(body);
                continue;
            } else {
                self.column(input, &path, false, at, ctx)
            };
            tests.push(
                Predicate::test(
                    column,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]),
            );
        }
        let any = Predicate::some_of(tests);
        Some(if negated {
            Predicate::not(Predicate::settle(any.at(place, &[])).at(place, &[]))
        } else {
            any
        })
    }

    // unproved(pending #5246)
    pub(super) fn within_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::In(left, within, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        // The type of a column of a data table is a setting of the table.
        let settled = !matches!(right.is, Kind::Column(..));
        let (name, column) = match &right.is {
            Kind::List(name) => (name.clone(), "value".to_owned()),
            Kind::Column(table, column) => (table.clone(), column.clone()),
            _ => return self.boxed_truth(expr, ctx),
        };
        let nocase = *nocase;
        let case = match self.typed(left) {
            Typed::Text => self.case_of(nocase, None),
            Typed::Plain | Typed::Enum(_) => None,
        };
        let tested = self.value(left, ctx, depth + 1);
        let place = self.session.place(at);
        let via = self.session.via().to_vec();
        let item = Term::field(&column, None).at(place, &via);
        let given = Term::param("v").at(place, &via);
        let meets = match within {
            Within::Cidr => Predicate::test(given, Op::Cidr, vec![item], Truth::False),
            Within::Regex => {
                let case = self
                    .case_of(nocase, None)
                    .unwrap_or_else(|| Choice::of(Case::Exact));
                Predicate::test(
                    given,
                    Op::Regex(case, Dialect::Re2, "", Span::Part),
                    vec![item],
                    Truth::False,
                )
            }
            Within::Plain => {
                let equal = Predicate::test(
                    given.again(),
                    Op::Eq(case),
                    vec![item.again()],
                    Truth::False,
                );
                if settled {
                    equal
                } else {
                    let regex = Op::Regex(
                        self.case_of(nocase, None)
                            .unwrap_or_else(|| Choice::of(Case::Exact)),
                        Dialect::Re2,
                        "",
                        Span::Part,
                    );
                    let network =
                        Predicate::test(given.again(), Op::Cidr, vec![item.again()], Truth::False);
                    let pattern = Predicate::test(given, regex, vec![item], Truth::False);
                    let tests = [equal, network, pattern].map(|t| t.at(place, &via));
                    Predicate::one_of(&self.profile.unknown("column_type"), tests.into())
                }
            }
        }
        .at(place, &via);
        let count = crate::form::Aggregate::new("n", crate::form::Agg::Rows).at(place, &via);
        let plan = crate::form::Plan::reference(&name, vec![column])
            .at(place, &via)
            .filter(meets)
            .at(place, &via)
            .group(
                crate::form::Keys::None,
                vec![count],
                crate::words::OnEmpty::Row,
            )
            .at(place, &via);
        let found = Term::scalar(plan, "n")
            .with(
                "params",
                list(vec![list(vec![
                    text("v"),
                    tested.json(),
                ])]),
            )
            .at(place, &via);
        let zero = Term::constant(Constant::Int(0)).at(place, &via);
        Predicate::test(found, Op::Gt, vec![zero], Truth::False)
    }
}

/// The column of a reference a path reads.
pub(super) fn one_of_reference(path: &fields::Path) -> String {
    fields::written(
        path.steps
            .iter()
            .take_while(|s| matches!(s, fields::Step::Field { .. }))
            .cloned()
            .collect::<Vec<_>>()
            .as_slice(),
    )
}

/// The fields a grouped field of Search stands for, as the search syntax
/// reference lists them.
pub(super) fn grouped_fields(name: &str) -> Option<&'static [&'static str]> {
    Some(match name.to_ascii_lowercase().as_str() {
        "domain" => &[
            "about.administrative_domain",
            "about.asset.network_domain",
            "network.dns.questions.name",
            "network.dns_domain",
            "principal.administrative_domain",
            "principal.asset.network_domain",
            "target.administrative_domain",
            "target.asset.hostname",
            "target.asset.network_domain",
            "target.hostname",
        ],
        "email" => &[
            "intermediary.user.email_addresses",
            "network.email.from",
            "network.email.to",
            "principal.user.email_addresses",
            "security_result.about.user.email_addresses",
            "target.user.email_addresses",
        ],
        "file_path" => &[
            "principal.file.full_path",
            "principal.process.file.full_path",
            "principal.process.parent_process.file.full_path",
            "target.file.full_path",
            "target.process.file.full_path",
            "target.process.parent_process.file.full_path",
        ],
        "hash" => &[
            "about.file.md5",
            "about.file.sha1",
            "about.file.sha256",
            "principal.process.file.md5",
            "principal.process.file.sha1",
            "principal.process.file.sha256",
            "security_result.about.file.sha256",
            "target.file.md5",
            "target.file.sha1",
            "target.file.sha256",
            "target.process.file.md5",
            "target.process.file.sha1",
            "target.process.file.sha256",
        ],
        "hostname" => &[
            "intermediary.hostname",
            "observer.hostname",
            "principal.asset.hostname",
            "principal.hostname",
            "src.asset.hostname",
            "src.hostname",
            "target.asset.hostname",
            "target.hostname",
        ],
        "ip" => &[
            "intermediary.ip",
            "observer.ip",
            "principal.artifact.ip",
            "principal.asset.ip",
            "principal.ip",
            "src.artifact.ip",
            "src.asset.ip",
            "src.ip",
            "target.artifact.ip",
            "target.asset.ip",
            "target.ip",
        ],
        "namespace" => &["principal.namespace", "src.namespace", "target.namespace"],
        "process_id" => &[
            "principal.process.parent_process.pid",
            "principal.process.parent_process.product_specific_process_id",
            "principal.process.pid",
            "principal.process.product_specific_process_id",
            "target.process.parent_process.pid",
            "target.process.parent_process.product_specific_process_id",
            "target.process.pid",
            "target.process.product_specific_process_id",
        ],
        "user" => &[
            "about.user.userid",
            "observer.user.userid",
            "principal.user.user_display_name",
            "principal.user.userid",
            "principal.user.windows_sid",
            "src.user.userid",
            "target.user.user_display_name",
            "target.user.userid",
            "target.user.windows_sid",
        ],
        _ => return None,
    })
}
