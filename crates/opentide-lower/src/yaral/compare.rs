//! Comparisons, patterns, lists and Search's grouped fields.
//!
//! Proved: [`Compare::read`] keeps a comparison's sense, [`Compare::swapped`]
//! is it with its sides the other way round, and [`compared_terms`] makes of two
//! terms what [`meaning::compared`](super::meaning::compared) says of their
//! values. [`matched`] and [`regexed`] are a `/regex/` test, [`text_term`] a
//! text with the reading that is taken, and [`listed_in`] an `in` of a list or of
//! a data table's column, as [`meaning::contained`](super::meaning::contained)
//! says it. [`grouped_fields`] names the fields of Search's groups as the meaning
//! does, [`field_has`] looks for a text under a field's repeated levels and
//! [`any_field`] joins the fields of a group.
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
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys as keyed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_open_pred, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, on_texts, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any as some_true;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, column as column_of_value, key_lists, key_maps, keys, listed,
    one, texts, turned, two_to,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
use opentide_yaral::reading::{Call, Kind, Part, Sign, Within};
use vstd::prelude::*;

use super::expr::{is_literal, regex_literal};
use super::fields::{self, Raw};
#[cfg(verus_keep_ghost)]
use super::fields::{ends_repeated, raw_of, steps_of, zero_of};
use super::funcs::string_of;
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::kinds::{case_json, reads_case};
use super::kinds::{pattern_case, unknown};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::{Ctx, Lowering};
use crate::form::Via;
use crate::form::{
    Agg, Aggregate, Choice, Constant, Keys, Op, Plan, Predicate, Term, Unknown, Value as _, list,
    object, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, dressed, each, each_pair, each_says, lemma_absent,
    lemma_dressed, lemma_dressed_plan, lemma_dressed_term, lemma_plain_options, lemma_test,
    lemma_there, lemma_usual,
    nodes::{aggregate_json, is_node, lemma_reference_says, says_aggregate},
    op_says, put_in, says, says_plan, says_term, written,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::lookup::{
    counts, counts_rows, lemma_count_aggregate, lemma_group_of_all, lemma_one_set,
    lemma_passing_rows, lemma_scalar_count, lemma_scalar_with, lemma_some_passed, passed, rows_are,
    rows_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_any_tells, lemma_each, lemma_not_tells, lemma_plain_gives,
    lemma_some_tells, second, tells, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words;
use crate::words::{As, Case, Dialect, OnEmpty, Span, Truth};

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
spec fn made_as(
    t: means::Test,
    e: Env,
    sign: Sign,
    case: words::Case,
    enums: bool,
    time: bool,
) -> bool {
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
pub(super) proof fn lemma_test_reads(
    w: World,
    t: means::Test,
    at: Scope,
    v: Value,
    values: Seq<Value>,
)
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
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::pred(w, means::Predicate::Test(t), here) matches Ok(u) && (
    u is True <==> test(w.env, w.module.tokenizers, t, v, values) is True)) by {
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
        forall|a: Value, b: Value| #[trigger]
            compare(e, own, t, a, b) == compare(e, other, p, a, b),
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
        p.op is Eq && m.op is Eq || p.op is Lt && m.op is Gt || p.op is Gt && m.op is Lt
            || p.op is Le && m.op is Ge || p.op is Ge && m.op is Le,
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
        == (y is Missing && exists|i: int| 0 <= i < of_x.len() && (#[trigger] of_x[i]) is Missing))
        by {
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
        assert forall|i: int| 0 <= i < 1 implies gives(
            w,
            #[trigger] t.values[i],
            at,
            seq![b][i],
        ) by {}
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
    let asked = regexed(of, case, written, missing);
    proof_decl! { let ghost first = asked; }
    let r = if negated { asked.negated() } else { asked };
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
            !meaning::passes(q, meaning::regex(), case, v, Value::Str(pattern), Truth::False, None)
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
verus! {

/// Whether a part is the list, or the data table's column, that these name.
pub open spec fn refers(right: Kind, table: Text, column: Text, listed_only: bool) -> bool {
    match right {
        Kind::List(name) => name@ == table && column == "value"@ && listed_only,
        Kind::Column(name, col) => name@ == table && col@ == column && !listed_only,
        _ => false,
    }
}

/// The operator of the meaning that an operator of `in` is.
spec fn item_operator(op: Op) -> means::Op {
    match op {
        Op::Eq(_) => means::Op::Eq,
        Op::Cidr => means::Op::Cidr,
        _ => meaning::regex(),
    }
}

/// An operator that `in` asks: `=`, a network or a `/regex/`.
spec fn of_in(op: Op) -> bool {
    ||| op is Eq
    ||| op is Cidr
    ||| op matches Op::Regex(_, dialect, flags, span) && dialect == Dialect::Re2 && flags@.len()
        == 0 && span == Span::Part
}

/// The case that an operator reads as.
spec fn operator_case(op: Op, e: Env, case: words::Case) -> bool {
    forall|c: means::Choice<words::Case>| #[trigger] case_says(op, c) ==> taken(e, c) == case
}

/// One of several predicates tells what the one that is taken tells.
proof fn lemma_open_among(w: World, open: means::Open<means::Predicate>, at: Scope, hold: Seq<bool>)
    requires
        open.candidates matches Some(of) && of.len() == hold.len() && of.len() > 0 && forall|i: int|

            0 <= i < of.len() ==> tells(w, #[trigger] of[i], at, hold[i]),
    ensures
        tells(
            w,
            means::Predicate::Open(open),
            at,
            hold[if (w.env.opened)(open.id).nth < hold.len() {
                (w.env.opened)(open.id).nth as int
            } else {
                0
            }],
        ),
{
    reveal(tells);
    broadcast use lemma_open_pred;

    let of = open.candidates->0;
    let n = if (w.env.opened)(open.id).nth < of.len() {
        (w.env.opened)(open.id).nth as int
    } else {
        0
    };
    assert(tells(w, of[n], at, hold[n]));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::pred(w, means::Predicate::Open(open), here) matches Ok(t) && (
    t is True <==> hold[n])) by {
        assert(opentide_semantics::meaning::pred(w, means::Predicate::Open(open), here)
            == opentide_semantics::meaning::pred(w, of[n], here));
    }
}

/// A test with nothing put on it is [`meaning::passes`].
proof fn lemma_item_test(
    q: meaning::Asked,
    t: means::Test,
    op: means::Op,
    case: words::Case,
    v: Value,
    item: Value,
)
    requires
        t.op == op,
        op is Eq || op is Cidr || op == meaning::regex(),
        taken(q.world.env, t.case) == case,
        t.matches == means::Choice::Set(words::Quantor::Any),
        t.elements == means::Choice::Set(words::Elements::Any),
        t.convert is None,
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::False),
        t.both_missing == means::Choice::Set(Truth::False),
    ensures
        (test(q.world.env, q.world.module.tokenizers, t, v, seq![item]) is True) == meaning::passes(
            q,
            op,
            case,
            v,
            item,
            Truth::False,
            None,
        ),
{
    hide(compare);
    let e = q.world.env;
    let own = q.world.module.tokenizers;
    let none = Map::<Text, Text>::empty();
    let p = passing(op, case, v, Truth::False, None);
    let given = seq![item];
    assert forall|x: Value, y: Value| #[trigger]
        compare(e, own, t, x, y) == compare(e, none, p, x, y) by {
        if op is Eq {
            lemma_compare_same(e, own, none, t, p, x, y);
        } else if op is Cidr {
            lemma_compare_network(e, own, none, t, p, x, y);
        } else {
            lemma_compare_regex(e, own, none, t, p, x, y);
        }
    }
    let of = compared_with(given, words::Elements::Any);
    lemma_outcome_same(e, own, none, t, p, one(v), of);
    lemma_spelled(e, own, t, v, given);
    lemma_spelled(e, none, p, v, given);
}

/// Nor a network.
proof fn lemma_compare_network(
    e: Env,
    own: Map<Text, Text>,
    other: Map<Text, Text>,
    t: means::Test,
    p: means::Test,
    x: Value,
    y: Value,
)
    requires
        t.op is Cidr,
        p.op is Cidr,
    ensures
        compare(e, own, t, x, y) == compare(e, other, p, x, y),
{
}

/// A value and the one it stands for meet the same.
proof fn lemma_meets_one(
    q: meaning::Asked,
    within: Within,
    listed_only: bool,
    nocase: bool,
    case: words::Case,
    v: Value,
    item: Value,
)
    ensures
        meaning::meets(q, within, listed_only, nocase, case, v, one(item)) == meaning::meets(
            q,
            within,
            listed_only,
            nocase,
            case,
            v,
            item,
        ),
{
    opentide_semantics::value::lemma_one_is_settled(item);
    assert forall|op: means::Op, c: words::Case| #[trigger]
        meaning::passes(q, op, c, v, one(item), Truth::False, None) == meaning::passes(
            q,
            op,
            c,
            v,
            item,
            Truth::False,
            None,
        ) by {
        lemma_passes_one(q, op, c, v, item);
    }
}

proof fn lemma_passes_one(
    q: meaning::Asked,
    op: means::Op,
    case: words::Case,
    v: Value,
    item: Value,
)
    ensures
        meaning::passes(q, op, case, v, one(item), Truth::False, None) == meaning::passes(
            q,
            op,
            case,
            v,
            item,
            Truth::False,
            None,
        ),
{
    hide(compare);
    opentide_semantics::value::lemma_one_is_settled(item);
    let e = q.world.env;
    let none = Map::<Text, Text>::empty();
    let p = passing(op, case, v, Truth::False, None);
    let each = |u: Value|
        match one(u) {
            Value::List(items) => if items.len() == 0 {
                seq![Value::Missing]
            } else {
                items
            },
            u => seq![u],
        };
    assert(seq![one(item)].map_values(each) =~= seq![item].map_values(each));
    assert(compared_with(seq![one(item)], words::Elements::Any) =~= compared_with(
        seq![item],
        words::Elements::Any,
    ));
    lemma_spelled(e, none, p, v, seq![item]);
    lemma_spelled(e, none, p, v, seq![one(item)]);
}

} // verus!
verus! {

/// Whether one of some values is a text: `=` of each.
pub open spec fn some_equal(
    q: meaning::Asked,
    c: words::Case,
    values: Seq<Value>,
    text: Text,
) -> bool {
    exists|k: int|
        0 <= k < values.len() && meaning::equals(q, c, #[trigger] values[k], Value::Str(text))
}

/// What a repeated field leads to: what each element of its list leads to, and
/// nothing where the list is missing.
pub open spec fn spread(list: Value, below: spec_fn(Value) -> Seq<Value>) -> Seq<Value> {
    if list is Missing {
        Seq::empty()
    } else {
        listed(list).map_values(below).flatten()
    }
}

/// `values` are what a path leads to: without repeated levels, the leaf; under
/// each level, the values of every element of its list.
pub open spec fn ranges(
    w: World,
    levels: Seq<(Term, String)>,
    leaf: Term,
    at: Scope,
    values: Seq<Value>,
) -> bool
    decreases levels.len(),
{
    if levels.len() == 0 {
        values.len() == 1 && worth(w, leaf, at, values[0])
    } else {
        exists|list: Value, below: spec_fn(Value) -> Seq<Value>|
            #![trigger spread(list, below), worth(w, levels[0].0, at, list)]
            {
                &&& worth(w, levels[0].0, at, list)
                &&& values == spread(list, below)
                &&& forall|i: int, here: Scope|
                    0 <= i < listed(list).len() && alike(here, at) ==> ranges(
                        w,
                        levels.drop_first(),
                        leaf,
                        #[trigger] here.element(i as nat, levels[0].1@, listed(list)[i]),
                        below(listed(list)[i]),
                    )
            }
    }
}

/// What `!=` makes of whether one was found.
pub open spec fn unless(negated: bool, found: bool) -> bool {
    found != negated
}

/// One of some joined values is the text when one of one of them is.
proof fn lemma_flattened(q: meaning::Asked, c: words::Case, of: Seq<Seq<Value>>, text: Text)
    ensures
        some_equal(q, c, of.flatten(), text) == exists|i: int|
            0 <= i < of.len() && some_equal(q, c, #[trigger] of[i], text),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::<Value>::empty());
    } else {
        let (first, rest) = (of.first(), of.drop_first());
        lemma_flattened(q, c, rest, text);
        assert(of.flatten() == first + rest.flatten());
        lemma_joined(q, c, first, rest.flatten(), text);
        if some_equal(q, c, of.flatten(), text) && !some_equal(q, c, first, text) {
            let i = choose|i: int|
                0 <= i < rest.len() && some_equal(q, c, #[trigger] rest[i], text);
            assert(some_equal(q, c, of[i + 1], text));
        }
        if exists|i: int| 0 <= i < of.len() && some_equal(q, c, #[trigger] of[i], text) {
            let i = choose|i: int| 0 <= i < of.len() && some_equal(q, c, #[trigger] of[i], text);
            if i > 0 {
                assert(some_equal(q, c, rest[i - 1], text));
            }
        }
    }
}

/// One of two joined lists of values is the text when one of either is.
proof fn lemma_joined(q: meaning::Asked, c: words::Case, a: Seq<Value>, b: Seq<Value>, text: Text)
    ensures
        some_equal(q, c, a + b, text) == (some_equal(q, c, a, text) || some_equal(q, c, b, text)),
{
    let whole = a + b;
    let item = Value::Str(text);
    if some_equal(q, c, whole, text) {
        let k = choose|k: int|
            0 <= k < whole.len() && meaning::equals(q, c, #[trigger] whole[k], item);
        if k < a.len() {
            assert(meaning::equals(q, c, a[k], item));
        } else {
            assert(meaning::equals(q, c, b[k - a.len()], item));
        }
    }
    if some_equal(q, c, a, text) {
        let k = choose|k: int| 0 <= k < a.len() && meaning::equals(q, c, #[trigger] a[k], item);
        assert(meaning::equals(q, c, whole[k], item));
    }
    if some_equal(q, c, b, text) {
        let k = choose|k: int| 0 <= k < b.len() && meaning::equals(q, c, #[trigger] b[k], item);
        assert(meaning::equals(q, c, whole[a.len() + k], item));
    }
}

/// A repeated field leads to the text when an element of its list does.
proof fn lemma_spread(
    q: meaning::Asked,
    c: words::Case,
    list: Value,
    below: spec_fn(Value) -> Seq<Value>,
    text: Text,
)
    ensures
        some_equal(q, c, spread(list, below), text) == (!(list is Missing) && exists|i: int|
            0 <= i < listed(list).len() && some_equal(
                q,
                c,
                below(#[trigger] listed(list)[i]),
                text,
            )),
{
    if !(list is Missing) {
        let of = listed(list).map_values(below);
        lemma_flattened(q, c, of, text);
        if exists|i: int| 0 <= i < of.len() && some_equal(q, c, #[trigger] of[i], text) {
            let i = choose|i: int| 0 <= i < of.len() && some_equal(q, c, #[trigger] of[i], text);
            assert(some_equal(q, c, below(listed(list)[i]), text));
        }
        if exists|i: int|
            0 <= i < listed(list).len() && some_equal(
                q,
                c,
                below(#[trigger] listed(list)[i]),
                text,
            ) {
            let i = choose|i: int|
                0 <= i < listed(list).len() && some_equal(
                    q,
                    c,
                    below(#[trigger] listed(list)[i]),
                    text,
                );
            assert(some_equal(q, c, of[i], text));
        }
    } else {
        assert(spread(list, below) =~= Seq::<Value>::empty());
    }
}

/// `any` of each field's test finds the text in all their values.
proof fn lemma_any_of(
    q: meaning::Asked,
    ps: Seq<means::Predicate>,
    tests: Seq<Predicate>,
    at: Scope,
    c: words::Case,
    text: Text,
    found: Seq<Seq<Value>>,
)
    requires
        each_says(tests, ps),
        found.len() == tests.len(),
        forall|i: int|
            0 <= i < tests.len() ==> true_when(
                q.world,
                #[trigger] tests[i],
                at,
                some_equal(q, c, found[i], text),
            ),
    ensures
        tells(q.world, means::Predicate::Any(ps), at, some_equal(q, c, found.flatten(), text)),
{
    let hold = Seq::new(tests.len(), |i: int| some_equal(q, c, found[i], text));
    assert forall|i: int| 0 <= i < ps.len() implies tells(
        q.world,
        #[trigger] ps[i],
        at,
        hold[i],
    ) by {
        assert(says(tests[i].formal(), ps[i]));
        assert(true_when(q.world, tests[i], at, some_equal(q, c, found[i], text)));
    }
    lemma_any_tells(q.world, ps, at, hold);
    lemma_flattened(q, c, found, text);
    let one = exists|i: int| 0 <= i < hold.len() && hold[i];
    let other = exists|i: int| 0 <= i < found.len() && some_equal(q, c, #[trigger] found[i], text);
    if one {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        assert(some_equal(q, c, found[i], text));
    }
    if other {
        let i = choose|i: int| 0 <= i < found.len() && some_equal(q, c, #[trigger] found[i], text);
        assert(hold[i]);
    }
    assert(one == other);
}

} // verus!
/// A test of one value with another, with nothing put on it.
#[verus_spec(r =>
    ensures
        of_in(op) ==> forall|q: meaning::Asked, at: Scope, v: Value, item: Value, c: words::Case|
            #![trigger worth(q.world, of, at, v), worth(q.world, value, at, item), operator_case(op, q.world.env, c)]
            worth(q.world, of, at, v) && worth(q.world, value, at, item) && operator_case(op, q.world.env, c)
                ==> true_when(q.world, r, at, meaning::passes(q, item_operator(op), c, v, item, Truth::False, None)),
)]
fn item_test(of: Term, op: Op, value: Term) -> Predicate {
    proof_decl! { let ghost (tested, asked, against) = (of, op, value); }
    let values = vec![value];
    proof_decl! { let ghost given = values@; }
    let r = Predicate::test(of, op, values, Truth::False);
    proof! {
        reveal_strlit("");
        assert(given =~= seq![against]);
        if of_in(asked) {
            assert forall|q: meaning::Asked, at: Scope, v: Value, item: Value, c: words::Case|
                #![trigger worth(q.world, tested, at, v), worth(q.world, against, at, item), operator_case(asked, q.world.env, c)]
                worth(q.world, tested, at, v) && worth(q.world, against, at, item) && operator_case(asked, q.world.env, c)
                    implies true_when(q.world, r, at, meaning::passes(q, item_operator(asked), c, v, item, Truth::False, None)) by {
                let w = q.world;
                let holds = meaning::passes(q, item_operator(asked), c, v, item, Truth::False, None);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
                    Truth::False.lemma_reads();
                    lemma_usual(r.formal(), tested.formal(), asked, each(seq![against]), Truth::False.formal(), p);
                    let t = p->Test_0;
                    assert(each(seq![against])->List_0[0] == against.formal());
                    assert(says_term(against.formal(), t.values[0]));
                    assert(t.values.len() == 1);
                    assert(gives(w, t.test, at, v));
                    assert forall|i: int| 0 <= i < 1 implies gives(w, #[trigger] t.values[i], at, seq![item][i]) by {}
                    lemma_test_reads(w, t, at, v, seq![item]);
                    assert(t.op == item_operator(asked)) by {
                        if let Op::Regex(_, dialect, flags, span) = asked {
                            Dialect::Re2.lemma_reads();
                            Span::Part.lemma_reads();
                            assert(t.op matches means::Op::Regex(_, f, _) && f =~= Seq::<char>::empty());
                        }
                    }
                    assert(case_says(asked, t.case));
                    lemma_item_test(q, t, item_operator(asked), c, v, item);
                }
            }
        }
    }
    r
}

/// Whether a value meets a row's: `=`, a network or a `/regex/`, and, of a data
/// table's column with neither word, one of the three, which is open.
#[verus_spec(r =>
    ensures
        why.name() == "yaral:column_type"@ ==> forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
            #![trigger worth(q.world, given, at, v), worth(q.world, item, at, it), meaning::meets(q, within, listed_only, nocase, c, v, it)]
            worth(q.world, given, at, v) && worth(q.world, item, at, it)
                && reads_case(case_json(case), q.world.env, c)
                && reads_case(Some(loose.formal()), q.world.env, meaning::case_of(q, nocase, None))
                ==> true_when(q.world, r, at, meaning::meets(q, within, listed_only, nocase, c, v, it)),
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the terms, the cases and the place"
)]
fn met_by(
    within: Within,
    listed_only: bool,
    case: Option<Choice<Case>>,
    loose: Choice<Case>,
    given: Term,
    item: Term,
    why: &Unknown,
    place: ByteSpan,
    via: &[Via],
) -> Predicate {
    proof_decl! { let ghost (of, against, folding, lax) = (given, item, case, loose); }
    match within {
        Within::Cidr => {
            let r = item_test(given, Op::Cidr, item);
            proof! {
                assert forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
                    #![trigger worth(q.world, of, at, v), worth(q.world, against, at, it), meaning::meets(q, within, listed_only, nocase, c, v, it)]
                    worth(q.world, of, at, v) && worth(q.world, against, at, it)
                        implies true_when(q.world, r, at, meaning::meets(q, within, listed_only, nocase, c, v, it)) by {
                    assert(operator_case(Op::Cidr, q.world.env, words::Case::Exact));
                }
            }
            r
        }
        Within::Regex => {
            let test = Op::Regex(loose, Dialect::Re2, "", Span::Part);
            proof_decl! { let ghost asked = test; }
            let r = item_test(given, test, item);
            proof! {
                reveal_strlit("");
                assert forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
                    #![trigger worth(q.world, of, at, v), worth(q.world, against, at, it), meaning::meets(q, within, listed_only, nocase, c, v, it)]
                    worth(q.world, of, at, v) && worth(q.world, against, at, it)
                        && reads_case(Some(lax.formal()), q.world.env, meaning::case_of(q, nocase, None))
                        implies true_when(q.world, r, at, meaning::meets(q, within, listed_only, nocase, c, v, it)) by {
                    assert(operator_case(asked, q.world.env, meaning::case_of(q, nocase, None)));
                }
            }
            r
        }
        Within::Plain => {
            if listed_only {
                let equality = Op::Eq(case);
                proof_decl! { let ghost equal_op = equality; }
                let r = item_test(given, equality, item);
                proof! {
                    assert forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
                        #![trigger worth(q.world, of, at, v), worth(q.world, against, at, it), meaning::meets(q, within, listed_only, nocase, c, v, it)]
                        worth(q.world, of, at, v) && worth(q.world, against, at, it)
                            && reads_case(case_json(folding), q.world.env, c)
                            implies true_when(q.world, r, at, meaning::meets(q, within, listed_only, nocase, c, v, it)) by {
                        assert(operator_case(equal_op, q.world.env, c));
                    }
                }
                r
            } else {
                any_of_three(case, loose, given, item, why, place, via)
            }
        }
    }
}

/// A data table's column with neither `cidr` nor `regex`: which of `=`, a
/// network and a `/regex/` it is asked with is open.
#[verus_spec(r =>
    ensures
        why.name() == "yaral:column_type"@ ==> forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
            #![trigger worth(q.world, given, at, v), worth(q.world, item, at, it), meaning::meets(q, Within::Plain, false, nocase, c, v, it)]
            worth(q.world, given, at, v) && worth(q.world, item, at, it)
                && reads_case(case_json(case), q.world.env, c)
                && reads_case(Some(loose.formal()), q.world.env, meaning::case_of(q, nocase, None))
                ==> true_when(q.world, r, at, meaning::meets(q, Within::Plain, false, nocase, c, v, it)),
)]
fn any_of_three(
    case: Option<Choice<Case>>,
    loose: Choice<Case>,
    given: Term,
    item: Term,
    why: &Unknown,
    place: ByteSpan,
    via: &[Via],
) -> Predicate {
    proof_decl! { let ghost (of, against, folding, lax) = (given, item, case, loose); }
    let equality = Op::Eq(case);
    proof_decl! { let ghost equal_op = equality; }
    let (first_given, first_item) = (given.again(), item.again());
    let (second_given, second_item) = (given.again(), item.again());
    proof_decl! {
        let ghost copies = (first_given, first_item, second_given, second_item);
    }
    let equal = item_test(first_given, equality, first_item);
    let network = item_test(second_given, Op::Cidr, second_item);
    let regex = Op::Regex(loose, Dialect::Re2, "", Span::Part);
    proof_decl! { let ghost regex_op = regex; }
    let pattern = item_test(given, regex, item);
    proof_decl! { let ghost bare = seq![equal, network, pattern]; }
    let tests = vec![
        equal.at(place, via),
        network.at(place, via),
        pattern.at(place, via),
    ];
    proof_decl! { let ghost placed = tests@; }
    let r = Predicate::one_of(why, tests);
    proof! {
        reveal_strlit("");
        if why.name() == "yaral:column_type"@ {
            assert forall|q: meaning::Asked, at: Scope, v: Value, it: Value, nocase: bool, c: words::Case|
                #![trigger worth(q.world, of, at, v), worth(q.world, against, at, it), meaning::meets(q, Within::Plain, false, nocase, c, v, it)]
                worth(q.world, of, at, v) && worth(q.world, against, at, it)
                    && reads_case(case_json(folding), q.world.env, c)
                    && reads_case(Some(lax.formal()), q.world.env, meaning::case_of(q, nocase, None))
                    implies true_when(q.world, r, at, meaning::meets(q, Within::Plain, false, nocase, c, v, it)) by {
                let w = q.world;
                let looser = meaning::case_of(q, nocase, None);
                assert(operator_case(equal_op, w.env, c));
                assert(operator_case(Op::Cidr, w.env, words::Case::Exact));
                assert(operator_case(regex_op, w.env, looser));
                let hold = seq![
                    meaning::equals(q, c, v, it),
                    meaning::passes(q, means::Op::Cidr, words::Case::Exact, v, it, Truth::False, None),
                    meaning::passes(q, meaning::regex(), looser, v, it, Truth::False, None),
                ];
                assert(worth(w, copies.0, at, v) && worth(w, copies.1, at, it));
                assert(worth(w, copies.2, at, v) && worth(w, copies.3, at, it));
                assert(true_when(w, bare[0], at, hold[0]));
                assert(true_when(w, bare[1], at, hold[1]));
                assert(true_when(w, bare[2], at, hold[2]));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    at,
                    meaning::meets(q, Within::Plain, false, nocase, c, v, it),
                ) by {
                    let open = p->Open_0;
                    let parts = open.candidates->0;
                    assert forall|i: int| 0 <= i < parts.len() implies tells(w, #[trigger] parts[i], at, hold[i]) by {
                        assert(says(placed[i].formal(), parts[i]));
                        lemma_dressed(placed[i].formal(), bare[i].formal(), parts[i]);
                    }
                    lemma_open_among(w, open, at, hold);
                }
            }
        }
    }
    r
}

/// The count of the rows of a plan, in the column `n`, which is 0 of none.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> counts(p) && says_plan(rows.formal(), *p->Group_input),
)]
fn counting(rows: Plan, place: ByteSpan, via: &[Via]) -> Plan {
    proof_decl! { let ghost input = rows.formal(); }
    let count = Aggregate::new("n", Agg::Rows);
    proof_decl! { let ghost made = count.formal(); }
    let count = count.at(place, via);
    proof_decl! { let ghost placed = count.formal(); }
    let aggs = vec![count];
    proof_decl! { let ghost listed_aggs = aggs@; }
    let grouped = rows.group(Keys::None, aggs, OnEmpty::Row);
    proof_decl! { let ghost node = grouped.formal(); }
    let r = grouped.at(place, via);
    proof! {
        let on = OnEmpty::Row;
        on.lemma_reads();
        let members = seq![
            ("input"@, input),
            ("keys"@, formal::Json::List(Seq::empty())),
            ("aggs"@, formal::Json::List(seq![placed])),
            ("on_empty"@, on.formal()),
        ];
        let none = Seq::<(String, Term)>::empty();
        assert(each_pair(none)->List_0 =~= Seq::<formal::Json>::empty());
        assert(each(listed_aggs)->List_0 =~= seq![placed]);
        assert(seq![("input"@, input), ("keys"@, each_pair(none))] + Seq::<(Seq<char>, formal::Json)>::empty()
            + seq![("aggs"@, each(listed_aggs))] + seq![("on_empty"@, on.formal())] =~= members);
        assert(is_node(node, "group"@, members));
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies counts(p) && says_plan(input, *p->Group_input) by {
            lemma_dressed_plan(r.formal(), node, p);
            lemma_group_of_all(node, input, placed, on.formal(), p);
            lemma_rows_aggregate(made, placed, p->Group_aggs[0]);
        }
    }
    r
}

verus! {

/// What counts the rows is read as that, wherever it is written.
proof fn lemma_rows_aggregate(made: formal::Json, placed: formal::Json, a: means::Aggregate)
    requires
        made == aggregate_json("n"@, Agg::Rows),
        dressed(placed, made),
        says_aggregate(placed, a),
    ensures
        counts_rows(a),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let of = seq![("name"@, formal::Json::Str("n"@)), ("agg"@, formal::Json::Str("count"@))];
    assert(made->Object_0 =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(made, "of"@) is None);
    assert(get(made, "where"@) is None);
    assert(get(made, "estimate"@) is None);
    lemma_count_aggregate(placed, a);
}

/// A `reference` is read as the table it names.
proof fn lemma_reference(j: formal::Json, name: Text, columns: formal::Json, p: means::Plan)
    requires
        is_node(j, "reference"@, seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Reference { name: of, .. } && of == name,
{
    reveal_strlit("node");
    reveal_strlit("name");
    reveal_strlit("columns");
    reveal_strlit("reference");
    let of = seq![
        ("node"@, formal::Json::Str("reference"@)),
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ];
    assert(seq![("node"@, formal::Json::Str("reference"@))] + seq![
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ] =~= of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(j, "node"@) == member(of, "node"@));
    assert(get(j, "name"@) == member(of, "name"@));
    lemma_reference_says(j, p);
}

/// Some row of the table that `in` names meets the value exactly when
/// [`meaning::contained`] holds.
proof fn lemma_contained(
    q: meaning::Asked,
    within: Within,
    listed_only: bool,
    nocase: bool,
    case: words::Case,
    v: Value,
    right: Kind,
    table: Text,
    col: Text,
)
    requires
        refers(right, table, col, listed_only),
    ensures
        meaning::contained(q, within, nocase, case, v, right) == meaning::some_row_meets(
            q,
            within,
            listed_only,
            nocase,
            case,
            v,
            table,
            col,
        ),
{
}

/// A power of two is above nothing.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// A count is above 0 where it is not 0.
proof fn lemma_above_zero(w: World, t: means::Test, n: nat)
    requires
        t.op == means::Op::Gt,
        t.case == means::Choice::Set(words::Case::Exact),
        t.matches == means::Choice::Set(words::Quantor::Any),
        t.elements == means::Choice::Set(words::Elements::Any),
        t.convert is None,
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::False),
        t.both_missing == means::Choice::Set(Truth::False),
    ensures
        (test(w.env, w.module.tokenizers, t, Value::Int(n as int), seq![Value::Int(0)]) is True)
            == (n > 0),
{
    let e = w.env;
    let own = w.module.tokenizers;
    let given = seq![Value::Int(0)];
    let of = compared_with(given, words::Elements::Any);
    reveal_with_fuel(Seq::flatten, 2);
    reveal_with_fuel(one, 2);
    assert(of =~= seq![Value::Int(0)]) by {
        assert(given.len() == 1);
    }
    let big = two_to(1074);
    lemma_two_to(1074);
    assert(n * big > 0 <==> n > 0) by (nonlinear_arith)
        requires
            big > 0,
            n >= 0,
    ;
    assert(0int * big == 0);
    let said = compare(e, own, t, Value::Int(n as int), Value::Int(0));
    assert(said is True <==> n > 0);
    let each = of.map_values(|v: Value| compare(e, own, t, Value::Int(n as int), v));
    assert(each =~= seq![said]);
    assert(each.contains(each[0]));
    assert(beside(e, own, t, of)(Value::Int(n as int)) == some_true(each));
    lemma_spelled(e, own, t, Value::Int(n as int), given);
}

/// What a term has in one place it has wherever the same can be read.
proof fn lemma_gives_alike(w: World, x: means::Term, a: Scope, b: Scope, v: Value)
    requires
        gives(w, x, a, v),
        alike(b, a),
    ensures
        gives(w, x, b, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, b) implies (opentide_semantics::meaning::term(
        w,
        x,
        here,
    ) matches Ok(u) && u == v) by {
        assert(alike(here, a));
    }
}

/// A parameter has what is passed in under its name.
proof fn lemma_param_passed(w: World, x: means::Term, at: Scope, name: Text, own: Value)
    requires
        x == means::Term::Param(name),
        at.params.contains_pair(name, own),
    ensures
        gives(w, x, at, own),
{
    reveal(opentide_semantics::meaning::term);
    reveal(gives);
}

} // verus!
/// `v in %list` and `v in %table.column`: whether some row of the table meets
/// the value, which the rows are counted for.
#[verus_spec(r =>
    ensures
        why.name() == "yaral:column_type"@ ==> forall|q: meaning::Asked, at: Scope, v: Value, nocase: bool, c: words::Case, right: Kind|
            #![trigger worth(q.world, tested, at, v), meaning::contained(q, within, nocase, c, v, right)]
            worth(q.world, tested, at, v) && reads_case(case_json(case), q.world.env, c)
                && reads_case(Some(loose.formal()), q.world.env, meaning::case_of(q, nocase, None))
                && refers(right, table@, column@, listed_only)
                ==> true_when(q.world, r, at, meaning::contained(q, within, nocase, c, v, right)),
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the table, the terms, the cases and the place"
)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
fn listed_in(
    table: &str,
    column: &str,
    listed_only: bool,
    within: Within,
    case: Option<Choice<Case>>,
    loose: Choice<Case>,
    tested: Term,
    why: &Unknown,
    place: ByteSpan,
    via: &[Via],
) -> Predicate {
    proof_decl! { let ghost (passed_in, folding, lax) = (tested, case, loose); }
    let item = Term::field(column, None);
    proof_decl! { let ghost field = item; }
    let item = item.at(place, via);
    proof_decl! { let ghost placed_item = item; }
    let given = Term::param("v");
    proof_decl! { let ghost param = given; }
    let given = given.at(place, via);
    proof_decl! { let ghost placed_given = given; }
    let same = met_by(
        within,
        listed_only,
        case,
        loose,
        given,
        item,
        why,
        place,
        via,
    );
    proof_decl! { let ghost met = same; }
    let meets = same.at(place, via);
    proof_decl! { let ghost condition_of = meets; }
    let columns = vec![column.to_owned()];
    proof_decl! { let ghost named_columns = columns@; }
    let rows = Plan::reference(table, columns);
    proof_decl! { let ghost bare = rows.formal(); }
    let rows = rows.at(place, via);
    proof_decl! { let ghost reference = rows.formal(); }
    let rows = rows.filter(meets);
    proof_decl! { let ghost filter = rows.formal(); }
    let rows = rows.at(place, via);
    proof_decl! { let ghost filtered = rows.formal(); }
    let counted = counting(rows, place, via);
    proof_decl! { let ghost plan = counted.formal(); }
    let members = vec![
        ("scalar", counted.json()),
        ("column", text("n")),
        ("params", list(vec![list(vec![text("v"), tested.json()])])),
    ];
    proof_decl! { let ghost asked = members@; }
    let found = Term::from_json(object(members));
    proof_decl! { let ghost unplaced = found; }
    let found = found.at(place, via);
    proof_decl! { let ghost count = found; }
    let zero = Term::constant(Constant::Int(0));
    proof_decl! { let ghost nought = zero; }
    let zero = zero.at(place, via);
    proof_decl! { let ghost placed_zero = zero; }
    let values = vec![zero];
    proof_decl! { let ghost given_zero = values@; }
    let r = Predicate::test(found, Op::Gt, values, Truth::False);
    proof! {
        let passing_in = passed_in.formal();
        let two = formal::Json::List(seq![formal::Json::Str("v"@), passing_in]);
        let scalar = seq![
            ("scalar"@, plan),
            ("column"@, formal::Json::Str("n"@)),
            ("params"@, formal::Json::List(seq![two])),
        ];
        assert(written(asked) =~= scalar) by {
            let params = json(asked[2].1);
            assert(params->List_0.len() == 1);
            assert(params->List_0[0]->List_0 =~= two->List_0);
            assert(params->List_0 =~= seq![two]);
        }
        assert(unplaced.formal() == formal::Json::Object(scalar));
        assert(given_zero =~= seq![placed_zero]);
        if why.name() == "yaral:column_type"@ {
            assert forall|q: meaning::Asked, at: Scope, v: Value, nocase: bool, c: words::Case, right: Kind|
                #![trigger worth(q.world, passed_in, at, v), meaning::contained(q, within, nocase, c, v, right)]
                worth(q.world, passed_in, at, v) && reads_case(case_json(folding), q.world.env, c)
                    && reads_case(Some(lax.formal()), q.world.env, meaning::case_of(q, nocase, None))
                    && refers(right, table@, column@, listed_only)
                    implies true_when(q.world, r, at, meaning::contained(q, within, nocase, c, v, right)) by {
                let w = q.world;
                let holds = meaning::contained(q, within, nocase, c, v, right);
                let passes = |row: Record|
                    meaning::meets(q, within, listed_only, nocase, c, v, one(column_of_value(Value::Map(row), column@)));
                let stored_rows = rows_of(w, table@);
                let n = passed(stored_rows, passes, stored_rows.len());
                assert forall|x: means::Term| #[trigger] says_term(count.formal(), x) implies gives(w, x, at, Value::Int(n as int)) by {
                    lemma_dressed_term(count.formal(), unplaced.formal(), x);
                    lemma_scalar_with(plan, "n"@, "v"@, passing_in, x);
                    let p = *x->Scalar_0;
                    let params = x->Scalar_2;
                    let input = *p->Group_input;
                    assert(gives(w, params[0].1, at, v));
                    assert(says_plan(filtered, input));
                    lemma_dressed_plan(filtered, filter, input);
                    let inner = *input->Filter_input;
                    let condition = input->Filter_condition;
                    assert(says(condition_of.formal(), condition));
                    lemma_dressed_plan(reference, bare, inner);
                    lemma_reference(bare, table@, each(named_columns), inner);
                    assert forall|here: Scope| here.params.contains_pair("v"@, v) implies #[trigger] tells(w, condition, here, passes(here.row)) by {
                        let it = one(column_of_value(Value::Map(here.row), column@));
                        assert(worth(w, placed_given, here, v)) by {
                            assert forall|y: means::Term| #[trigger] says_term(placed_given.formal(), y) implies gives(w, y, here, v) by {
                                lemma_dressed_term(placed_given.formal(), param.formal(), y);
                                lemma_param_passed(w, y, here, "v"@, v);
                            }
                        }
                        assert(worth(w, placed_item, here, it)) by {
                            assert forall|y: means::Term| #[trigger] says_term(placed_item.formal(), y) implies gives(w, y, here, it) by {
                                lemma_dressed_term(placed_item.formal(), field.formal(), y);
                                lemma_plain_gives(w, y, here, it);
                            }
                        }
                        assert(true_when(w, met, here, passes(here.row)));
                        lemma_dressed(condition_of.formal(), met.formal(), condition);
                    }
                    let given = seq![("v"@, v)];
                    assert forall|sc: Scope| (given.len() == 1 ==> sc.params.contains_pair(given[0].0, given[0].1)) implies #[trigger] rows_are(w, input, sc, n) by {
                        lemma_passing_rows(w, input, sc, table@, v, passes);
                    }
                    assert forall|there: Scope| #[trigger] alike(there, at) implies keyed::set(Seq::empty(), sets(w, params), there.part(0)) == Ok::<Record, Stop>(given) by {
                        assert(alike(there.part(0), at));
                        lemma_gives_alike(w, params[0].1, at, there.part(0), v);
                        lemma_one_set(w, params, there.part(0), v);
                    }
                    lemma_scalar_count(w, x, at, given, n);
                }
                lemma_some_passed(stored_rows, passes, stored_rows.len());
                let table_rows = (w.env.references)(table@);
                assert(stored_rows.len() == table_rows.len());
                assert forall|i: int| 0 <= i < table_rows.len() implies #[trigger] passes(stored_rows[i])
                    == meaning::meets(q, within, listed_only, nocase, c, v, column_of_value(Value::Map(stored(table_rows[i])), column@)) by {
                    assert(stored_rows[i] == stored(table_rows[i]));
                    lemma_meets_one(q, within, listed_only, nocase, c, v, column_of_value(Value::Map(stored_rows[i]), column@));
                }
                lemma_contained(q, within, listed_only, nocase, c, v, right, table@, column@);
                assert((n > 0) == holds) by {
                    if n > 0 {
                        let i = choose|i: int| 0 <= i < stored_rows.len() && #[trigger] passes(stored_rows[i]);
                        assert(meaning::meets(q, within, listed_only, nocase, c, v, column_of_value(Value::Map(stored(table_rows[i])), column@)));
                    }
                    if holds {
                        let i = choose|i: int| 0 <= i < table_rows.len() && meaning::meets(
                            q,
                            within,
                            listed_only,
                            nocase,
                            c,
                            v,
                            column_of_value(Value::Map(stored(#[trigger] table_rows[i])), column@),
                        );
                        assert(passes(stored_rows[i]));
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
                    Truth::False.lemma_reads();
                    lemma_usual(r.formal(), count.formal(), Op::Gt, each(given_zero), Truth::False.formal(), p);
                    let t = p->Test_0;
                    assert(each(given_zero)->List_0[0] == placed_zero.formal());
                    assert(says_term(placed_zero.formal(), t.values[0]));
                    assert(gives(w, t.values[0], at, Value::Int(0))) by {
                        lemma_dressed_term(placed_zero.formal(), nought.formal(), t.values[0]);
                        lemma_plain_gives(w, t.values[0], at, Value::Int(0));
                    }
                    assert(t.values.len() == 1);
                    assert(gives(w, t.test, at, Value::Int(n as int)));
                    assert forall|i: int| 0 <= i < 1 implies gives(w, #[trigger] t.values[i], at, seq![Value::Int(0)][i]) by {}
                    lemma_test_reads(w, t, at, Value::Int(n as int), seq![Value::Int(0)]);
                    lemma_above_zero(w, t, n);
                }
            }
        }
    }
    r
}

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
            let path = group_path(field);
            let (levels, leaf) = if path
                .steps
                .iter()
                .any(|s| matches!(s, fields::Step::Field { repeated: true, .. }))
            {
                let made = self.inputs[input].quantified(self.profile, &path, place);
                (made.levels, made.leaf)
            } else {
                (Vec::new(), self.column(input, &path, false, at, ctx))
            };
            let case = self.case_of(nocase, Some(&value));
            tests.push(field_has(levels, leaf, case, &value, place));
        }
        Some(any_field(tests, negated, place))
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
        let loose = self
            .case_of(nocase, None)
            .unwrap_or_else(|| Choice::of(Case::Exact));
        let why = unknown("column_type");
        let tested = self.value(left, ctx, depth + 1);
        let place = self.session.place(at);
        let via = self.session.via();
        listed_in(
            &name, &column, settled, *within, case, loose, tested, &why, place, via,
        )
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
#[verus_spec(r =>
    ensures
        match r {
            Some(fields) => meaning::grouped(name@) == Some(
                fields@.map_values(|f: &str| f@),
            ),
            None => meaning::grouped(name@) is None,
        },
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
#[expect(clippy::too_many_lines, reason = "one arm for each group")]
pub(super) fn grouped_fields(name: &str) -> Option<&'static [&'static str]> {
    let mut lower = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == name@,
            lower@ =~= name@.take(iter.index() as int).map_values(|c: char| ascii_lower(c)),
    ))]
    for c in name.chars() {
        lower.push(if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        });
    }
    proof! { assert(lower@ =~= name@.map_values(|c: char| ascii_lower(c))); }
    let fields: &'static [&'static str] = if lower.as_str() == "domain" {
        &[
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
        ]
    } else if lower.as_str() == "email" {
        &[
            "intermediary.user.email_addresses",
            "network.email.from",
            "network.email.to",
            "principal.user.email_addresses",
            "security_result.about.user.email_addresses",
            "target.user.email_addresses",
        ]
    } else if lower.as_str() == "file_path" {
        &[
            "principal.file.full_path",
            "principal.process.file.full_path",
            "principal.process.parent_process.file.full_path",
            "target.file.full_path",
            "target.process.file.full_path",
            "target.process.parent_process.file.full_path",
        ]
    } else if lower.as_str() == "hash" {
        &[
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
        ]
    } else if lower.as_str() == "hostname" {
        &[
            "intermediary.hostname",
            "observer.hostname",
            "principal.asset.hostname",
            "principal.hostname",
            "src.asset.hostname",
            "src.hostname",
            "target.asset.hostname",
            "target.hostname",
        ]
    } else if lower.as_str() == "ip" {
        &[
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
        ]
    } else if lower.as_str() == "namespace" {
        &["principal.namespace", "src.namespace", "target.namespace"]
    } else if lower.as_str() == "process_id" {
        &[
            "principal.process.parent_process.pid",
            "principal.process.parent_process.product_specific_process_id",
            "principal.process.pid",
            "principal.process.product_specific_process_id",
            "target.process.parent_process.pid",
            "target.process.parent_process.product_specific_process_id",
            "target.process.pid",
            "target.process.product_specific_process_id",
        ]
    } else if lower.as_str() == "user" {
        &[
            "about.user.userid",
            "observer.user.userid",
            "principal.user.user_display_name",
            "principal.user.userid",
            "principal.user.windows_sid",
            "src.user.userid",
            "target.user.user_display_name",
            "target.user.userid",
            "target.user.windows_sid",
        ]
    } else {
        return None;
    };
    Some(fields)
}

/// The names a dotted name writes.
#[verus_spec(r =>
    ensures
        raw_of(r@) == meaning::names(field@, Seq::empty()),
)]
fn dotted_names(field: &str) -> Vec<Raw> {
    let mut names: Vec<Raw> = Vec::new();
    let mut word = String::new();
    proof! {
        assert(field@.skip(0) =~= field@);
        assert(raw_of(names@) =~= Seq::<meaning::Written>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == field@,
            raw_of(names@) + meaning::names(field@.skip(iter.index() as int), word@)
                == meaning::names(field@, Seq::empty()),
    ))]
    for c in field.chars() {
        proof_decl! {
            let ghost (before, gathered, rest) = (names@, word@, field@.skip(iter.index() as int));
        }
        proof! {
            assert(rest.len() > 0 && rest[0] == c);
            assert(rest.drop_first() =~= field@.skip(iter.index() as int + 1));
        }
        if c == '.' {
            names.push(Raw::Name(word));
            word = String::new();
            proof! {
                assert(raw_of(names@) =~= raw_of(before) + seq![meaning::Written::Name(gathered)]);
                assert(raw_of(names@) + meaning::names(rest.drop_first(), Seq::empty())
                    =~= raw_of(before) + meaning::names(rest, gathered));
            }
        } else {
            word.push(c);
        }
    }
    proof_decl! { let ghost (before, gathered) = (names@, word@); }
    proof! { assert(field@.skip(field@.len() as int) =~= Seq::<char>::empty()); }
    names.push(Raw::Name(word));
    proof! { assert(raw_of(names@) =~= raw_of(before) + seq![meaning::Written::Name(gathered)]); }
    names
}

/// The catalogue's path of a field a group stands for. None of them names a
/// root, so each is read off the event.
#[verus_spec(r =>
    ensures
        meaning::rooted(meaning::names(field@, Seq::empty()))
            == (meaning::Root::Event, meaning::names(field@, Seq::empty())) ==> ({
            let path = meaning::typed_path(Seq::empty(), meaning::names(field@, Seq::empty()));
            &&& steps_of(r.steps@) == path.steps
            &&& zero_of(r.zero, path.ty)
            &&& r.list == ends_repeated(path.steps)
        }),
)]
fn group_path(field: &str) -> fields::Path {
    let raw = dotted_names(field);
    fields::walk(fields::Root::Event, &raw)
}

/// Whether a field, or an element it leads to under its repeated levels, is the
/// text. `values` are the ones the levels lead to.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, values: Seq<Value>, c: words::Case|
            #![trigger ranges(q.world, levels@, leaf, at, values), reads_case(case_json(case), q.world.env, c)]
            ranges(q.world, levels@, leaf, at, values)
                && reads_case(case_json(case), q.world.env, c)
                ==> true_when(q.world, r, at, some_equal(q, c, values, value@)),
)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
fn field_has(
    levels: Vec<(Term, String)>,
    leaf: Term,
    case: Option<Choice<Case>>,
    value: &str,
    place: ByteSpan,
) -> Predicate {
    proof_decl! { let ghost (all, last, folding) = (levels@, leaf, case); }
    let mut levels = levels;
    let text = written_text(value, place, &[]);
    proof_decl! { let ghost against = text; }
    let equality = Op::Eq(case);
    proof_decl! { let ghost equal_op = equality; }
    let tested = item_test(leaf, equality, text);
    proof_decl! { let ghost bare = tested; }
    let mut body = tested.at(place, &[]);
    proof! {
        assert(all.subrange(all.len() as int, all.len() as int) =~= Seq::<(Term, String)>::empty());
        assert forall|q: meaning::Asked, at: Scope, values: Seq<Value>, c: words::Case|
            #![trigger ranges(q.world, all.subrange(all.len() as int, all.len() as int), last, at, values), reads_case(case_json(folding), q.world.env, c)]
            ranges(q.world, all.subrange(all.len() as int, all.len() as int), last, at, values)
                && reads_case(case_json(folding), q.world.env, c)
                implies true_when(q.world, body, at, some_equal(q, c, values, value@)) by {
            let v = values[0];
            let item = Value::Str(value@);
            assert(operator_case(equal_op, q.world.env, c));
            assert(worth(q.world, against, at, item));
            assert(worth(q.world, last, at, v));
            assert(true_when(q.world, bare, at, meaning::equals(q, c, v, item)));
            assert(some_equal(q, c, values, value@) == meaning::equals(q, c, v, item)) by {
                if meaning::equals(q, c, v, item) {
                    assert(meaning::equals(q, c, values[0], item));
                }
            }
            assert forall|p: means::Predicate| #[trigger] says(body.formal(), p)
                implies tells(q.world, p, at, some_equal(q, c, values, value@)) by {
                lemma_dressed(body.formal(), bare.formal(), p);
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            levels@.len() <= all.len(),
            levels@ == all.subrange(0, levels@.len() as int),
            forall|q: meaning::Asked, at: Scope, values: Seq<Value>, c: words::Case|
                #![trigger ranges(q.world, all.subrange(levels@.len() as int, all.len() as int), last, at, values), reads_case(case_json(folding), q.world.env, c)]
                ranges(q.world, all.subrange(levels@.len() as int, all.len() as int), last, at, values)
                    && reads_case(case_json(folding), q.world.env, c)
                    ==> true_when(q.world, body, at, some_equal(q, c, values, value@)),
        ensures
            levels@.len() == 0,
        decreases levels@.len()
    ))]
    while let Some((list_term, element)) = levels.pop() {
        proof_decl! {
            let ghost n = levels@.len() as int;
            let ghost inner = body;
            let ghost (list_of, name) = (list_term, element@);
        }
        proof! {
            assert((list_of, element) == all[n]);
            assert(levels@ =~= all.subrange(0, n));
        }
        let some = Predicate::some(list_term, &element, body);
        proof_decl! { let ghost wrapped = some; }
        body = some.at(place, &[]);
        proof! {
            let suffix = all.subrange(n, all.len() as int);
            let below_it = all.subrange(n + 1, all.len() as int);
            assert(suffix.drop_first() =~= below_it);
            assert(suffix[0] == all[n]);
            assert forall|q: meaning::Asked, at: Scope, values: Seq<Value>, c: words::Case|
                #![trigger ranges(q.world, suffix, last, at, values), reads_case(case_json(folding), q.world.env, c)]
                ranges(q.world, suffix, last, at, values)
                    && reads_case(case_json(folding), q.world.env, c)
                    implies true_when(q.world, body, at, some_equal(q, c, values, value@)) by {
                let w = q.world;
                let (list, below) = choose|list: Value, below: spec_fn(Value) -> Seq<Value>|
                    #![trigger spread(list, below), worth(w, suffix[0].0, at, list)]
                    {
                        &&& worth(w, suffix[0].0, at, list)
                        &&& values == spread(list, below)
                        &&& forall|i: int, here: Scope|
                            0 <= i < listed(list).len() && alike(here, at) ==> ranges(
                                w,
                                suffix.drop_first(),
                                last,
                                #[trigger] here.element(i as nat, suffix[0].1@, listed(list)[i]),
                                below(listed(list)[i]),
                            )
                    };
                let hold = |e: Value| some_equal(q, c, below(e), value@);
                lemma_spread(q, c, list, below, value@);
                let found = some_equal(q, c, values, value@);
                assert forall|p: means::Predicate| #[trigger] says(body.formal(), p)
                    implies tells(w, p, at, found) by {
                    lemma_dressed(body.formal(), wrapped.formal(), p);
                    let x = p->Some_0;
                    let held = p->Some_2;
                    assert(says_term(list_of.formal(), x));
                    assert(gives(w, x, at, list));
                    assert(says(inner.formal(), *held));
                    assert forall|i: int, here: Scope| 0 <= i < listed(list).len() && alike(here, at)
                        implies tells(
                        w,
                        *held,
                        #[trigger] here.element(i as nat, name, listed(list)[i]),
                        hold(listed(list)[i]),
                    ) by {
                        let e = listed(list)[i];
                        let there = here.element(i as nat, name, e);
                        assert(ranges(w, below_it, last, there, below(e)));
                        assert(true_when(w, inner, there, some_equal(q, c, below(e), value@)));
                    }
                    lemma_some_tells(w, x, name, *held, at, list, hold);
                    let any = !(list is Missing) && exists|i: int|
                        0 <= i < listed(list).len() && hold(#[trigger] listed(list)[i]);
                    assert(any == found);
                }
            }
        }
    }
    proof! { assert(all.subrange(0, all.len() as int) =~= all); }
    body
}

/// Any field of a group, or, `negated` for `!=`, none: `found` are the values
/// each field's test looks at.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, c: words::Case, text: Text, found: Seq<Seq<Value>>|
            #![trigger true_when(q.world, r, at, unless(negated, some_equal(q, c, found.flatten(), text)))]
            found.len() == tests@.len() && (forall|i: int|
                0 <= i < tests@.len() ==> true_when(
                    q.world,
                    #[trigger] tests@[i],
                    at,
                    some_equal(q, c, found[i], text),
                )) ==> true_when(
                q.world,
                r,
                at,
                unless(negated, some_equal(q, c, found.flatten(), text)),
            ),
)]
fn any_field(tests: Vec<Predicate>, negated: bool, place: ByteSpan) -> Predicate {
    proof_decl! { let ghost each_of = tests@; }
    let any = Predicate::some_of(tests);
    proof_decl! { let ghost either = any; }
    if negated {
        let placed = any.at(place, &[]);
        proof_decl! { let ghost placed_any = placed; }
        let settled = Predicate::settle(placed);
        proof_decl! { let ghost bare = settled; }
        let held = settled.at(place, &[]);
        proof_decl! { let ghost outer = held; }
        let r = Predicate::not(held);
        proof! {
            assert forall|q: meaning::Asked, at: Scope, c: words::Case, text: Text, found: Seq<Seq<Value>>|
                #![trigger true_when(q.world, r, at, unless(negated, some_equal(q, c, found.flatten(), text)))]
                found.len() == each_of.len() && (forall|i: int|
                    0 <= i < each_of.len() ==> true_when(
                        q.world,
                        #[trigger] each_of[i],
                        at,
                        some_equal(q, c, found[i], text),
                    )) implies true_when(
                    q.world,
                    r,
                    at,
                    unless(negated, some_equal(q, c, found.flatten(), text)),
                ) by {
                let w = q.world;
                let some = some_equal(q, c, found.flatten(), text);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, !some) by {
                    let inside = *p->Not_0;
                    assert(says(outer.formal(), inside));
                    lemma_dressed(outer.formal(), bare.formal(), inside);
                    let parts = *inside->Settle_0;
                    assert(says(placed_any.formal(), parts));
                    lemma_dressed(placed_any.formal(), either.formal(), parts);
                    lemma_any_of(q, parts->Any_0, each_of, at, c, text, found);
                    lemma_not_tells(w, parts, at, some);
                }
            }
        }
        r
    } else {
        proof! {
            assert forall|q: meaning::Asked, at: Scope, c: words::Case, text: Text, found: Seq<Seq<Value>>|
                #![trigger true_when(q.world, any, at, unless(negated, some_equal(q, c, found.flatten(), text)))]
                found.len() == each_of.len() && (forall|i: int|
                    0 <= i < each_of.len() ==> true_when(
                        q.world,
                        #[trigger] each_of[i],
                        at,
                        some_equal(q, c, found[i], text),
                    )) implies true_when(
                    q.world,
                    any,
                    at,
                    unless(negated, some_equal(q, c, found.flatten(), text)),
                ) by {
                let some = some_equal(q, c, found.flatten(), text);
                assert forall|p: means::Predicate| #[trigger] says(any.formal(), p) implies tells(q.world, p, at, some) by {
                    assert(p == means::Predicate::Any(p->Any_0));
                    lemma_any_of(q, p->Any_0, each_of, at, c, text, found);
                }
            }
        }
        any
    }
}
