//! Comparisons and ranges: a column within one bound or two.
//!
//! What is proved: it is true of an event exactly when `meaning` says that the
//! column has a value within them.
use opentide_core::ByteSpan;
use opentide_datadog::Profile as Surface;
use opentide_datadog::reading::Sign;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Reading, all_within, bounded, field_name, open_name, other, picks, readings,
    value_of, within,
};
use super::number::{self, Operand};
use super::place::{Lower, several, unknown_of};
#[cfg(verus_keep_ghost)]
use super::place::{each_when, formals};
#[cfg(verus_keep_ghost)]
use super::words::each_meets;
use crate::form::{Constant, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each as each_json, lemma_plain_options, lemma_test, plainly, put_in,
    says, says_term,
};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, beside, comes_to, decided, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_one_term_of_several, lemma_several_give};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_compared, lemma_constant_worth, lemma_each, lemma_text_worth, tells, there,
    true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{As, Elements, Truth};

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// A bound of a value.
#[verus_verify]
pub struct Bound {
    /// How a value stands to it.
    pub sign: Sign,
    /// It as a text.
    pub text: String,
    /// Where the query writes it.
    pub at: ByteSpan,
}

verus! {

/// The bounds in the definition.
pub open spec fn views(of: Seq<Bound>) -> Seq<(Sign, Text)> {
    of.map_values(|one: Bound| (one.sign, one.text@))
}

/// How a value stands to another, as numbers or as they are.
spec fn so(sign: Sign, number: bool, a: Value, b: Value) -> bool {
    &&& there(one(a))
    &&& there(b)
    &&& if number {
        meaning::stands_as_number(sign, one(a), b)
    } else {
        meaning::stands(sign, one(a), b)
    }
}

/// The operator of a sign.
spec fn is_sign(sign: Sign, op: means::Op) -> bool {
    match sign {
        Sign::Gt => op is Gt,
        Sign::Ge => op is Ge,
        Sign::Lt => op is Lt,
        Sign::Le => op is Le,
    }
}

/// What both sides are read as.
spec fn to(number: bool) -> Option<As> {
    if number {
        Some(As::Number)
    } else {
        None
    }
}

/// What is read as a number is one.
proof fn lemma_as_number(v: Value)
    ensures
        opentide_semantics::test::as_number(v) matches Some(n) ==> one(n) == n && !(n is Missing)
            && !(n is List) && !(n is Str),
{
}

/// A comparison under the operator of a sign says how the two stand.
proof fn lemma_so(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    number: bool,
    a: Value,
    b: Value,
)
    requires
        is_sign(sign, p.op),
        p.case == means::Choice::Set(Case::Exact),
        p.convert == match to(number) {
            Some(to) => Some(means::Choice::Set(to)),
            None => None,
        },
        one(b) == b,
        !(b is List),
    ensures
        compare(e, own, p, a, b) is True == so(sign, number, a, b),
{
    hide(opentide_semantics::test::in_network);
    hide(opentide_semantics::number::number);
    hide(opentide_semantics::number::cast);
    hide(formal::as_text);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::rank);
    opentide_semantics::value::lemma_one_is_settled(a);
    let x = one(a);
    assert(taken(e, p.case) is Exact);
    if there(x) && there(b) {
        lemma_as_number(x);
        lemma_as_number(b);
        let both = opentide_semantics::test::converted(to(number), x, b);
        if number {
            assert(both == match (
                opentide_semantics::test::as_number(x),
                opentide_semantics::test::as_number(b),
            ) {
                (Some(x), Some(y)) => Some((x, y)),
                _ => None,
            });
        } else {
            assert(both == Some((x, b)));
        }
    }
}

} // verus!
/// The operator of a sign.
#[verus_spec(r =>
    ensures
        forall|o: means::Op| #[trigger] crate::made::op_says(r, o) ==> is_sign(sign, o),
        forall|c: means::Choice<Case>| #[trigger] crate::made::case_says(r, c) ==> c == means::Choice::Set(Case::Exact),
)]
const fn op_of(sign: Sign) -> Op {
    match sign {
        Sign::Gt => Op::Gt,
        Sign::Ge => Op::Ge,
        Sign::Lt => Op::Lt,
        Sign::Le => Op::Le,
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Whether a value stands so to another: one of its values where it is a
    /// list, or `alone` as it is.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, b: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v), worth(w, than, s, b)]
                self.fits(q, w, s) && worth(w, of, s, v) && worth(w, than, s, b) && one(b) == b && !(b is List) ==>
                    true_when(w, r, s, if alone { so(sign, number, v, b) } else { exists|i: int| 0 <= i < listed(one(v)).len() && so(sign, number, #[trigger] listed(one(v))[i], b) }),
    )]
    fn stands(
        &self,
        of: Term,
        alone: bool,
        sign: Sign,
        than: Term,
        number: bool,
        at: ByteSpan,
    ) -> Predicate {
        let op = op_of(sign);
        let values = vec![than];
        proof_decl! { let ghost (given, asked) = (values@, op); }
        if !alone {
            let how = How {
                all: false,
                every: None,
                converted: if number { Some(As::Number) } else { None },
                negated: false,
                missing: Truth::False,
            };
            let made = tested(of, op, values, how);
            let r = self.at(made, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, v: Value, b: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v), worth(w, than, s, b)]
                    self.fits(q, w, s) && worth(w, of, s, v) && worth(w, than, s, b) && one(b) == b && !(b is List) implies
                        true_when(w, r, s, exists|i: int| 0 <= i < listed(one(v)).len() && so(sign, number, #[trigger] listed(one(v))[i], b)) by {
                    let hold = exists|i: int| 0 <= i < listed(one(v)).len() && so(sign, number, #[trigger] listed(one(v))[i], b);
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, hold) by {
                        assert(says(made.formal(), p));
                        let vs = seq![b];
                        assert(given =~= seq![than]);
                        assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, vs[i]) by {}
                        lemma_made_so_tells(w, p, of, asked, given, how, s, v, vs);
                        let t = p->Test_0;
                        lemma_passes_so(w.env, w.module.tokenizers, t.op, sign, number, how, v, b, vs);
                    }
                }
            }
            return r;
        }
        let first = Predicate::test(of, op, values, Truth::False);
        proof_decl! { let ghost start = first.formal(); }
        let second = if number {
            first.converted(As::Number)
        } else {
            first
        };
        proof_decl! { let ghost then = second.formal(); }
        let made = second.elements(Elements::Whole);
        let r = self.at(made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value, b: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v), worth(w, than, s, b)]
                self.fits(q, w, s) && worth(w, of, s, v) && worth(w, than, s, b) && one(b) == b && !(b is List) implies
                    true_when(w, r, s, so(sign, number, v, b)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so(sign, number, v, b)) by {
                    assert(says(made.formal(), p));
                    assert(given =~= seq![than]);
                    lemma_alone(start, then, made.formal(), of, asked, given, number, p);
                    let t = p->Test_0;
                    lemma_alone_tells(w, t, s, sign, number, v, b);
                }
            }
        }
        r
    }
}

verus! {

/// The usual test beside one value.
proof fn lemma_passes_so(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    sign: Sign,
    number: bool,
    how: How,
    v: Value,
    b: Value,
    given: Seq<Value>,
)
    requires
        given == seq![b],
        is_sign(sign, op),
        one(b) == b,
        !(b is List),
        how == (How {
            all: false,
            every: None,
            converted: to(number),
            negated: false,
            missing: Truth::False,
        }),
    ensures
        passes(e, own, op, Case::Exact, how, v, given) == exists|i: int|
            0 <= i < listed(one(v)).len() && so(sign, number, #[trigger] listed(one(v))[i], b),
{
    hide(compare);
    lemma_compared(given);
    let of = listed(one(v));
    let p = asking(op, Case::Exact, to(number));
    assert forall|i: int| 0 <= i < of.len() implies beside(
        e,
        own,
        op,
        Case::Exact,
        to(number),
        #[trigger] of[i],
        given,
        true,
        false,
    ) == so(sign, number, of[i], b) by {
        lemma_so(e, own, p, sign, number, of[i], b);
        assert(decided(e, own, op, Case::Exact, to(number), of[i], given[0], true) == so(
            sign,
            number,
            of[i],
            b,
        ));
    }
    if one(v) is Missing {
        assert(!so(sign, number, of[0], b));
    }
    if exists|i: int| 0 <= i < of.len() && so(sign, number, #[trigger] of[i], b) {
        let i = choose|i: int| 0 <= i < of.len() && so(sign, number, #[trigger] of[i], b);
        assert(beside(e, own, op, Case::Exact, to(number), of[i], given, true, false));
    }
}

/// What is read of a test that takes a value as it is.
proof fn lemma_alone(
    first: formal::Json,
    second: formal::Json,
    r: formal::Json,
    of: Term,
    op: Op,
    given: Seq<Term>,
    number: bool,
    p: means::Predicate,
)
    requires
        compares(first, of.formal(), op, each_json(given), Truth::False.formal()),
        if number {
            put_in(first, "as"@, As::Number.formal(), second)
        } else {
            second == first
        },
        put_in(second, "elements"@, Elements::Whole.formal(), r),
        says(r, p),
        given.len() == 1,
    ensures
        p matches means::Predicate::Test(t) && says_term(of.formal(), t.test) && t.values.len() == 1
            && says_term(given[0].formal(), t.values[0]) && crate::made::op_says(op, t.op)
            && crate::made::case_says(op, t.case) && is_alone(t, number),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    lemma_plain_options(first, of.formal(), op, each_json(given), Truth::False.formal());
    lemma_test(first, r, of.formal(), op, each_json(given), Truth::False.formal(), p);
    Truth::False.lemma_reads();
    Elements::Whole.lemma_reads();
    As::Number.lemma_reads();
    assert(each_json(given)->List_0[0] == given[0].formal());
}

/// Whether a test takes a value as it is, a list too.
spec fn is_alone(t: means::Test, number: bool) -> bool {
    &&& t.matches == means::Choice::Set(crate::words::Quantor::Any)
    &&& t.elements == means::Choice::Set(Elements::Whole)
    &&& t.negated == means::Choice::Set(false)
    &&& t.missing == means::Choice::Set(Truth::False)
    &&& t.both_missing == means::Choice::Set(Truth::False)
    &&& t.convert == match to(number) {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// It is true when its one comparison is.
proof fn lemma_alone_holds(e: Env, own: Map<Text, Text>, t: means::Test, v: Value, b: Value)
    requires
        t.matches == means::Choice::Set(crate::words::Quantor::Any),
        t.elements == means::Choice::Set(Elements::Whole),
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::False),
        t.both_missing == means::Choice::Set(Truth::False),
    ensures
        test(e, own, t, v, seq![b]) is True == compare(e, own, t, one(v), b) is True,
{
    hide(compare);
    reveal(test);
    let values = seq![b];
    assert(compared_with(values, Elements::Whole) == values);
    let each = values.map_values(|x: Value| compare(e, own, t, one(v), x));
    assert(each =~= seq![compare(e, own, t, one(v), b)]);
    assert(each.contains(each[0]));
    assert(opentide_semantics::truth::any(each) is True == each[0] is True);
    if one(v) is Missing && b is Missing {
        assert(values[0] is Missing);
        assert(!(compare(e, own, t, one(v), b) is True)) by {
            reveal(compare);
        }
    }
}

/// Such a test beside one value says how the two stand.
proof fn lemma_alone_tells(
    w: World,
    t: means::Test,
    at: Scope,
    sign: Sign,
    number: bool,
    v: Value,
    b: Value,
)
    requires
        is_alone(t, number),
        is_sign(sign, t.op),
        t.case == means::Choice::Set(Case::Exact),
        t.values.len() == 1,
        gives(w, t.test, at, v),
        gives(w, t.values[0], at, b),
        one(b) == b,
        !(b is List),
    ensures
        tells(w, means::Predicate::Test(t), at, so(sign, number, v, b)),
{
    hide(compare);
    let p = means::Predicate::Test(t);
    let (e, own) = (w.env, w.module.tokenizers);
    lemma_so(e, own, t, sign, number, one(v), b);
    opentide_semantics::value::lemma_one_is_settled(v);
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(u)
        && (u is True <==> so(sign, number, v, b))) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) == Ok::<Value, opentide_semantics::env::Stop>(b));
        if let Ok(all) = each(1, f) {
            assert(all[0] == b);
            assert(all =~= seq![b]);
            lemma_alone_holds(e, own, t, v, b);
        }
    }
}

} // verus!
/// How the two sides of a comparison are read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub enum Reads {
    /// Both as numbers.
    Number,
    /// As they are: a text is no number.
    AsItIs,
    /// The bound as a text, which only a text compares with.
    Text,
}

verus! {

impl Reads {
    /// It in the definition.
    pub open spec fn means(self) -> Reading {
        match self {
            Self::Number => Reading::Number,
            Self::AsItIs => Reading::AsItIs,
            Self::Text => Reading::Text,
        }
    }
}

/// Whether a column has a value within some bounds, in one reading.
pub open spec fn read_within(
    q: Asked,
    name: Text,
    bounds: Seq<(Sign, Text)>,
    how: Reading,
) -> bool {
    exists|i: int|
        0 <= i < listed(value_of(q, name)).len() && all_within(
            q,
            name,
            bounds,
            how,
            #[trigger] listed(value_of(q, name))[i],
        )
}

/// `bounded` of the column that the key names.
pub open spec fn column_within(q: Asked, name: Text, bounds: Seq<(Sign, Text)>) -> bool {
    let how = readings(q, name, bounds);
    exists|i: int, r: int|
        0 <= i < listed(value_of(q, name)).len() && 0 <= r < how.len() && all_within(
            q,
            name,
            bounds,
            #[trigger] how[r],
            #[trigger] listed(value_of(q, name))[i],
        )
}

/// The same as the facet of a field has it.
spec fn faceted(q: Asked, name: Text, bounds: Seq<(Sign, Text)>) -> bool {
    let nth = picks(q, field_name("facet_type"@, name), 3);
    if nth == 0 {
        read_within(q, name, bounds, Reading::Number)
    } else {
        read_within(q, name, bounds, Reading::AsItIs) || (nth == 2 && read_within(
            q,
            name,
            bounds,
            Reading::Text,
        ))
    }
}

/// Whether a value is one, and no list.
spec fn is_plain(v: Value) -> bool {
    one(v) == v && !(v is List)
}

/// What a bound is as a value.
spec fn beside_of(q: Asked, name: Text, text: Text, how: Reading) -> Value {
    match meaning::operand(text) {
        meaning::Operand::Number(n) if !(how is Text) => n,
        meaning::Operand::Duration(n, unit) if q.surface is Search => measured(q, name, n, unit),
        _ => Value::Str(text),
    }
}

/// Whether both sides are read as numbers.
spec fn as_numbers(text: Text, how: Reading) -> bool {
    meaning::operand(text) is Duration || how is Number
}

/// How a value stands to it is whether the bound holds it.
proof fn lemma_beside(
    q: Asked,
    name: Text,
    own: (Sign, Text),
    how: Reading,
    v: Value,
    b: Value,
    number: bool,
)
    requires
        b == beside_of(q, name, own.1, how),
        is_plain(b),
        number == as_numbers(own.1, how),
    ensures
        forall|x: Value| #[trigger] so(own.0, number, x, b) == within(q, name, own, how, x),
{
    hide(meaning::operand);
    assert forall|x: Value| #[trigger] so(own.0, number, x, b) == within(q, name, own, how, x) by {
        opentide_semantics::value::lemma_one_is_settled(x);
    }
}

/// How many nanoseconds a unit may be.
proof fn lemma_unit(text: Text, i: int)
    ensures
        meaning::with_unit(text, i) matches Some((_, unit)) ==> 0 < unit <= 604_800_000_000_000,
    decreases meaning::units().len() - i,
{
    if 0 <= i < meaning::units().len() {
        lemma_unit(text, i + 1);
    }
}

/// The unit that a field's measure has, as a number.
spec fn measured(q: Asked, name: Text, n: Value, unit: int) -> Value {
    let nth = picks(q, field_name("facet_unit"@, name), 9);
    if nth < 8 {
        meaning::in_measure(n, unit, meaning::measures()[nth])
    } else {
        Value::Missing
    }
}

/// A column in one reading, or in either of two.
proof fn lemma_readings(q: Asked, name: Text, bounds: Seq<(Sign, Text)>)
    ensures
        ({
            let how = readings(q, name, bounds);
            &&& how.len() == 1 ==> column_within(q, name, bounds) == read_within(
                q,
                name,
                bounds,
                how[0],
            )
            &&& how.len() == 2 ==> column_within(q, name, bounds) == (read_within(
                q,
                name,
                bounds,
                how[0],
            ) || read_within(q, name, bounds, how[1]))
        }),
{
    let how = readings(q, name, bounds);
    let of = listed(value_of(q, name));
    if column_within(q, name, bounds) {
        let (i, r) = choose|i: int, r: int|
            0 <= i < of.len() && 0 <= r < how.len() && all_within(
                q,
                name,
                bounds,
                #[trigger] how[r],
                #[trigger] of[i],
            );
        assert(all_within(q, name, bounds, how[r], of[i]));
        assert(read_within(q, name, bounds, how[r]));
        assert(r == 0 || r == 1);
    }
    assert forall|r: int|
        0 <= r < how.len() && read_within(q, name, bounds, #[trigger] how[r]) implies column_within(
        q,
        name,
        bounds,
    ) by {
        let i = choose|i: int|
            0 <= i < of.len() && all_within(q, name, bounds, how[r], #[trigger] of[i]);
        assert(all_within(q, name, bounds, how[r], of[i]));
    }
}

} // verus!
/// A number as a term.
#[verus_spec(r =>
    ensures
        is_plain(of.means()),
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means()),
)]
fn number_term(of: number::Num) -> Term {
    let constant = of.constant();
    proof_decl! { let ghost given = constant; }
    let r = Term::constant(constant);
    proof! {
        assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means()) by {
            lemma_constant_worth(w, given, r, s);
        }
    }
    r
}

/// A text as a term.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)),
)]
fn text_term(of: &str) -> Term {
    let r = Term::text(of);
    proof! {
        assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)) by {
            lemma_text_worth(w, r, s, of@);
        }
    }
    r
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A number with a time unit, in the unit of the field's measure: one of
    /// those that a measure has, or no value where it has none. Every number of
    /// one field has the same.
    #[verus_spec(r =>
        requires
            0 < unit <= 604_800_000_000_000,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, measured(q, name@, n.means(), unit as int)) && is_plain(measured(q, name@, n.means(), unit as int)),
    )]
    fn measured(&self, name: &str, n: number::Num, unit: i64, at: ByteSpan) -> Term {
        let why = unknown_of("facet_unit", name);
        let mut all: Vec<opentide_mir::Json> = Vec::new();
        proof_decl! { let ghost mut terms = Seq::<Term>::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= 8,
                0 < unit <= 604_800_000_000_000,
                terms.len() == i,
                forall|k: int| 0 <= k < i ==> is_plain(meaning::in_measure(n.means(), unit as int, #[trigger] meaning::measures()[k])),
                formals(all@) =~= terms.map_values(|one: Term| one.formal()),
                forall|w: World, s: Scope, k: int| #![trigger worth(w, terms[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k]))]
                    0 <= k < i ==> worth(w, terms[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k])),
            decreases 8 - i
        ))]
        while i < 8 {
            let one = number_term(number::in_measure(n, unit, i));
            proof_decl! { let ghost (before, new) = (terms, one); }
            proof! {
                terms = before.push(new);
                assert forall|w: World, s: Scope, k: int| #![trigger worth(w, terms[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k]))]
                    0 <= k < i + 1 implies worth(w, terms[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k])) by {
                    if k < i {
                        assert(worth(w, before[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k])));
                    } else {
                        assert(worth(w, new, s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k])));
                    }
                }
            }
            proof_decl! { let ghost made = all@; }
            all.push(one.json());
            proof! {
                assert(formals(all@) =~= formals(made).push(new.formal()));
                assert(terms.map_values(|one: Term| one.formal()) =~= before.map_values(|one: Term| one.formal()).push(new.formal()));
            }
            i += 1;
        }
        let none = Term::constant(Constant::Missing);
        proof_decl! { let ghost (before, new) = (terms, none); }
        proof_decl! { let ghost eight = all@; }
        all.push(none.json());
        proof_decl! { let ghost listed = all@; }
        let made = Term::from_json(several(&why, all));
        let r = self.placed(made, at);
        proof! {
            let given = before.push(new);
            assert(formals(listed) =~= formals(eight).push(new.formal()));
            assert(given.map_values(|one: Term| one.formal()) =~= before.map_values(|one: Term| one.formal()).push(new.formal()));
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, measured(q, name@, n.means(), unit as int)) by {
                let values = Seq::new(9, |k: int| if k < 8 { meaning::in_measure(n.means(), unit as int, meaning::measures()[k]) } else { Value::Missing });
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, measured(q, name@, n.means(), unit as int)) by {
                    assert(says_term(made.formal(), x));
                    lemma_one_term_of_several(made.formal(), why.name(), given, x);
                    let xs = x->Open_0.candidates->0;
                    lemma_constant_worth(w, Constant::Missing, new, s);
                    assert forall|k: int| 0 <= k < xs.len() implies gives(w, #[trigger] xs[k], s, values[k]) by {
                        assert(says_term(given[k].formal(), xs[k]));
                        if k < 8 {
                            assert(worth(w, before[k], s, meaning::in_measure(n.means(), unit as int, meaning::measures()[k])));
                        }
                    }
                    lemma_several_give(w, x, why.name(), s, values);
                }
            }
        }
        r
    }

    /// Whether a value of a column is within one bound: one of its values, or
    /// `alone` as it is.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v)]
                self.fits(q, w, s) && worth(w, of, s, v) ==>
                    true_when(w, r, s, if alone { within(q, name@, (bound.sign, bound.text@), how.means(), v) } else { exists|i: int| 0 <= i < listed(one(v)).len() && within(q, name@, (bound.sign, bound.text@), how.means(), #[trigger] listed(one(v))[i]) }),
    )]
    fn within_one(
        &self,
        name: &str,
        of: Term,
        alone: bool,
        bound: &Bound,
        how: Reads,
        at: ByteSpan,
    ) -> Predicate {
        let operand = number::operand(&bound.text);
        proof! { lemma_unit(bound.text@, 0); }
        let as_number = matches!(how, Reads::Number);
        let (value, number) = match operand {
            Operand::Number(n) => {
                if matches!(how, Reads::Text) {
                    (text_term(&bound.text), false)
                } else {
                    (number_term(n), as_number)
                }
            }
            // A time unit is read in a search, in the unit of the measure, and
            // matches nothing in a rule: there the text is no number.
            Operand::Duration(n, unit) => match self.surface {
                Surface::Rule => (text_term(&bound.text), true),
                Surface::Search => (self.measured(name, n, unit, bound.at), true),
            },
            Operand::Other => (text_term(&bound.text), as_number),
        };
        proof_decl! { let ghost bare = value; }
        let value = self.placed(value, bound.at);
        let r = self.stands(of, alone, bound.sign, value, number, at);
        proof! {
            let own = (bound.sign, bound.text@);
            assert forall|q: Asked, w: World, s: Scope, v: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v)]
                self.fits(q, w, s) && worth(w, of, s, v) implies
                    true_when(w, r, s, if alone { within(q, name@, own, how.means(), v) } else { exists|i: int| 0 <= i < listed(one(v)).len() && within(q, name@, own, how.means(), #[trigger] listed(one(v))[i]) }) by {
                let b = beside_of(q, name@, bound.text@, how.means());
                assert(worth(w, bare, s, b));
                assert(worth(w, value, s, b));
                lemma_beside(q, name@, own, how.means(), v, b, number);
            }
        }
        r
    }

    /// Whether one value of a column is within all bounds, in one reading.
    #[verus_spec(r =>
        requires
            bounds.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, read_within(q, name@, views(bounds@), how.means())),
    )]
    fn within_all(&self, name: &str, bounds: &[Bound], how: Reads, at: ByteSpan) -> Predicate {
        let field = self.field(name, at);
        if bounds.len() == 1 {
            let r = self.within_one(name, field, false, &bounds[0], how, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, read_within(q, name@, views(bounds@), how.means())) by {
                    let v = value_of(q, name@);
                    assert(worth(w, field, s, v));
                    lemma_one_bound(q, name@, bounds@, how.means());
                }
            }
            return r;
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= bounds.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i ==> true_when(w, tests@[k], s, within(q, name@, views(bounds@)[k], how.means(), s.elements["e"@])),
            decreases bounds.len() - i
        ))]
        while i < bounds.len() {
            let element = self.element(at);
            let one = self.within_one(name, element, true, &bounds[i], how, at);
            proof_decl! { let ghost (before, new) = (tests@, one); }
            tests.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, within(q, name@, views(bounds@)[k], how.means(), s.elements["e"@])) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    } else {
                        assert(worth(w, element, s, s.elements["e"@]));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let meets = self.all(tests, at);
        let r = self.some(field, meets, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, read_within(q, name@, views(bounds@), how.means())) by {
                let v = value_of(q, name@);
                let hold = |one: Value| all_within(q, name@, views(bounds@), how.means(), one);
                assert(worth(w, field, s, v));
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies true_when(w, meets, #[trigger] here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])) by {
                    let there = here.element(i as nat, "e"@, listed(v)[i]);
                    assert(self.fits(q, w, there));
                    let each = Seq::new(bounds@.len(), |k: int| within(q, name@, views(bounds@)[k], how.means(), listed(v)[i]));
                    assert(each_when(w, given, there, each));
                    assert((forall|k: int| 0 <= k < each.len() ==> each[k]) == hold(listed(v)[i])) by {
                        if forall|k: int| 0 <= k < each.len() ==> each[k] {
                            assert forall|k: int| 0 <= k < views(bounds@).len() implies within(q, name@, #[trigger] views(bounds@)[k], how.means(), listed(v)[i]) by {
                                assert(each[k]);
                            }
                        }
                    }
                }
                assert(each_meets(w, meets, s, v, hold));
                lemma_some_within(q, name@, views(bounds@), how.means(), hold);
            }
        }
        r
    }

    /// A column within one bound or two. Where the column has several values,
    /// one of them is within both.
    #[verus_spec(r =>
        requires
            bounds.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, column_within(q, name@, views(bounds@))),
    )]
    fn column_within(&self, name: &str, bounds: &[Bound], at: ByteSpan) -> Predicate {
        let (text, number) = kinds(bounds);
        if text {
            let as_text = self.within_all(name, bounds, Reads::Text, at);
            let as_number = self.within_all(name, bounds, Reads::Number, at);
            let r = self.either("range_of_text", as_text, as_number, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, column_within(q, name@, views(bounds@))) by {
                    lemma_readings(q, name@, views(bounds@));
                }
            }
            return r;
        }
        if !number {
            let r = self.within_all(name, bounds, Reads::Number, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, column_within(q, name@, views(bounds@))) by {
                    lemma_readings(q, name@, views(bounds@));
                }
            }
            return r;
        }
        let r = self.by_facet(name, bounds, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, column_within(q, name@, views(bounds@))) by {
                lemma_readings(q, name@, views(bounds@));
                assert(true_when(w, r, s, faceted(q, name@, views(bounds@))));
            }
        }
        r
    }

    /// A column within bounds that are numbers: one at least, and no text.
    #[verus_spec(r =>
        requires
            bounds.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, faceted(q, name@, views(bounds@))),
    )]
    fn by_facet(&self, name: &str, bounds: &[Bound], at: ByteSpan) -> Predicate {
        // What becomes of a text is the facet's to say.
        let why = unknown_of("facet_type", name);
        let as_number = self.within_all(name, bounds, Reads::Number, at);
        let numbers_only = self.within_all(name, bounds, Reads::AsItIs, at);
        let one = self.within_all(name, bounds, Reads::AsItIs, at);
        let other = self.within_all(name, bounds, Reads::Text, at);
        let two = vec![one, other];
        proof_decl! { let ghost both = two@; }
        let as_text = self.any(two, at);
        let all = vec![as_number, numbers_only, as_text];
        proof_decl! { let ghost given = all@; }
        let r = self.one_of(&why, all, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, faceted(q, name@, views(bounds@))) by {
                let b = views(bounds@);
                let (x, y, z) = (read_within(q, name@, b, Reading::Number), read_within(q, name@, b, Reading::AsItIs), read_within(q, name@, b, Reading::Text));
                assert(both =~= seq![one, other]);
                assert(each_when(w, both, s, seq![y, z]));
                assert(seq![y, z][0] == y && seq![y, z][1] == z);
                assert((exists|i: int| 0 <= i < seq![y, z].len() && seq![y, z][i]) == (y || z));
                assert(given =~= seq![as_number, numbers_only, as_text]);
                let hold = seq![x, y, y || z];
                assert(each_when(w, given, s, hold));
            }
        }
        r
    }

    /// The same of the column that a field's name is.
    #[verus_spec(r =>
        requires
            bounds.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, bounded(q, name@, views(bounds@))),
    )]
    pub fn bounded(&self, name: &str, bounds: &[Bound], at: ByteSpan) -> Predicate {
        let as_written = self.column_within(name, bounds, at);
        let Some(lower) = super::fields::other_key(name) else {
            return as_written;
        };
        let other = self.column_within(&lower, bounds, at);
        self.either("tag_key_case", as_written, other, at)
    }
}

/// Whether one of some bounds is no number, and whether one is.
#[verus_spec(r =>
    ensures
        r.0 == exists|i: int| 0 <= i < views(bounds@).len() && meaning::operand((#[trigger] views(bounds@)[i]).1) is Other,
        r.1 == exists|i: int| 0 <= i < views(bounds@).len() && meaning::operand((#[trigger] views(bounds@)[i]).1) is Number,
)]
fn kinds(bounds: &[Bound]) -> (bool, bool) {
    let mut text = false;
    let mut number = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bounds.len(),
            text == exists|k: int| 0 <= k < i && meaning::operand((#[trigger] views(bounds@)[k]).1) is Other,
            number == exists|k: int| 0 <= k < i && meaning::operand((#[trigger] views(bounds@)[k]).1) is Number,
        decreases bounds.len() - i
    ))]
    while i < bounds.len() {
        let one = number::operand(&bounds[i].text);
        proof! { assert(views(bounds@)[i as int].1 == bounds@[i as int].text@); }
        text = text || matches!(one, Operand::Other);
        number = number || matches!(one, Operand::Number(_));
        i += 1;
    }
    (text, number)
}

verus! {

/// Within all of one bound.
proof fn lemma_one_bound(q: Asked, name: Text, bounds: Seq<Bound>, how: Reading)
    requires
        bounds.len() == 1,
    ensures
        read_within(q, name, views(bounds), how) == exists|i: int|
            0 <= i < listed(one(value_of(q, name))).len() && within(
                q,
                name,
                (bounds[0].sign, bounds[0].text@),
                how,
                #[trigger] listed(one(value_of(q, name)))[i],
            ),
{
    opentide_semantics::value::lemma_one_is_settled(column(Value::Map(q.row), name));
    let of = listed(value_of(q, name));
    let all = views(bounds);
    assert(all[0] == (bounds[0].sign, bounds[0].text@));
    assert forall|i: int| 0 <= i < of.len() implies all_within(q, name, all, how, #[trigger] of[i])
        == within(q, name, all[0], how, of[i]) by {}
    if read_within(q, name, all, how) {
        let i = choose|i: int| 0 <= i < of.len() && all_within(q, name, all, how, #[trigger] of[i]);
        assert(within(q, name, all[0], how, of[i]));
    }
}

/// One value within all of them, of a column that has any.
proof fn lemma_some_within(
    q: Asked,
    name: Text,
    bounds: Seq<(Sign, Text)>,
    how: Reading,
    hold: spec_fn(Value) -> bool,
)
    requires
        bounds.len() > 0,
        forall|v: Value| #[trigger] hold(v) == all_within(q, name, bounds, how, v),
    ensures
        ({
            let v = value_of(q, name);
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])
        }) == read_within(q, name, bounds, how),
{
    let v = value_of(q, name);
    let of = listed(v);
    if read_within(q, name, bounds, how) {
        let i = choose|i: int|
            0 <= i < of.len() && all_within(q, name, bounds, how, #[trigger] of[i]);
        assert(hold(of[i]));
        assert(within(q, name, bounds[0], how, of[i]));
    }
    if exists|i: int| 0 <= i < of.len() && hold(#[trigger] of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && hold(#[trigger] of[i]);
        assert(all_within(q, name, bounds, how, of[i]));
    }
}

} // verus!
