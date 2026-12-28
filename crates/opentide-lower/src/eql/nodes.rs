//! What the nodes of an EQL sequence are written to say, and how the definition reads
//! them: the contracts of `sequence.rs` and `steps.rs` are in these words.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{dec, is_digits, parse_u64_spec};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Length, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_field, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dir, Elements, Place, StepTies};
use vstd::prelude::*;

/// The names of the members of a node, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

#[cfg(verus_keep_ghost)]
use super::Context;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::sequences::{number_of, span_of, unit_of};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Order, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_order, lemma_order_key, lemma_step_says, says_order, says_step};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, each as each_of, lemma_absent, lemma_under, put_in, says, says_plan, says_term,
    terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_all_tells, lemma_each, lemma_plain_gives, lemma_present_tells, plain,
    second, tells, there, usual,
};

verus! {

// The columns a request names.
/// The field of the time: the request's, or `@timestamp`.
pub open spec fn time_field(context: Context<'_>) -> Text {
    match context.timestamp {
        Some(name) => name@,
        None => "@timestamp"@,
    }
}

/// The column of the time.
pub open spec fn time_column(context: Context<'_>) -> Text {
    column_of(time_field(context))
}

/// The column of the field that breaks ties, where the request names one.
pub open spec fn tie_column(context: Context<'_>) -> Option<Text> {
    match context.tiebreaker {
        Some(name) => Some(doubled(name@)),
        None => None,
    }
}

// What a step asks of its row beside the rows of other steps.
/// What holds of a row of a step, by where it is read.
pub type Holds = spec_fn(World, Scope) -> bool;

/// Whether a value is read as a predicate that holds exactly then, wherever it stands.
pub open spec fn tells_always(j: formal::Json, holds: Holds) -> bool {
    forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(j, p), tells(w, p, at, holds(w, at))]
        says(j, p) ==> tells(w, p, at, holds(w, at))
}

/// The name of step `n`: its number, from 1.
pub open spec fn name_of_step(n: int) -> Text {
    decimal((n + 1) as nat)
}

/// The row of step `n` beside the row that is asked; none where it has no row yet.
pub open spec fn row_at(at: Scope, n: int) -> Record {
    if at.of.contains_key(name_of_step(n)) {
        at.of[name_of_step(n)]
    } else {
        Seq::empty()
    }
}

/// What a column of a row holds.
pub open spec fn held(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Whether a test of a module finds two times equal.
pub open spec fn is_same_time(w: World, own: Value, other: Value) -> bool {
    test(w.env, w.module.tokenizers, plain(means::Op::Eq, Case::Exact), own, seq![other]) is True
}

/// Whether a row is at another time than the row of each of these steps, by the column of
/// the time. A `None` among them is no step.
pub open spec fn is_apart_from(w: World, at: Scope, time: Text, steps: Seq<Option<usize>>) -> bool {
    forall|i: int|
        0 <= i < steps.len() && (#[trigger] steps[i]) is Some ==> !is_same_time(
            w,
            held(at.row, time),
            held(row_at(at, steps[i]->0 as int), time),
        )
}

/// That a row is at another time than the rows of some steps.
pub open spec fn apart_from(time: Text, steps: Seq<Option<usize>>) -> Holds {
    |w: World, at: Scope| is_apart_from(w, at, time, steps)
}

/// That a row is at another time than the row of one step.
pub open spec fn apart_from_one(time: Text, n: int) -> Holds {
    |w: World, at: Scope| !is_same_time(w, held(at.row, time), held(row_at(at, n), time))
}

/// An open value by its name in a profile: `eql:ties`.
pub open spec fn open_named(language: Text, name: Text) -> Text {
    language + seq![':'] + name
}

/// Whether a row can follow that of step `before`: it is at another time, both rows have the
/// column that breaks ties, or the answer to the open value `tiebreaker` says so.
pub open spec fn may_follow(time: Text, tie: Text, before: int, open: Text) -> Holds {
    |w: World, at: Scope|
        {
            ||| !is_same_time(w, held(at.row, time), held(row_at(at, before), time))
            ||| there(held(at.row, tie)) && there(held(row_at(at, before), tie))
            ||| !second(w.env, open)
        }
}

// `maxspan`.
/// The whole number a text writes as Rust's `str::parse::<i64>` reads it: a sign or none,
/// then digits, within 64 bits.
pub open spec fn count_said(text: Text) -> Option<int> {
    if text.len() > 0 && text[0] == '-' {
        let digits = text.drop_first();
        if is_digits(digits) && dec(digits) <= -(i64::MIN as int) {
            Some(-(dec(digits) as int))
        } else {
            None
        }
    } else {
        match parse_u64_spec(text) {
            Some(n) if n <= i64::MAX => Some(n as int),
            _ => None,
        }
    }
}

/// The nanoseconds of a `maxspan` as the module writes them: a count of one of the units
/// that fits in 64 bits.
pub open spec fn nanos_said(length: Length) -> Option<int> {
    match length.unit {
        Some(unit) => match (unit_of(unit@), count_said(length.count@)) {
            (Some(unit), Some(count)) => if i64::MIN <= count * unit <= i64::MAX {
                Some(count * unit)
            } else {
                None
            },
            _ => None,
        },
        None => None,
    }
}

/// The module writes the span the query means, wherever that fits in 64 bits.
pub proof fn lemma_span(length: Length)
    requires
        span_of(length) matches Some(span) && span <= i64::MAX,
    ensures
        nanos_said(length) == Some(span_of(length)->0),
        0 <= span_of(length)->0,
{
    let text = length.count@;
    let unit = unit_of(length.unit->0@)->0;
    lemma_number(text);
    let count = number_of(text);
    assert(count <= count * unit) by (nonlinear_arith)
        requires
            count > 0,
            unit >= 1,
    ;
    assert(text[0] != '-' && text[0] != '+') by {
        assert('0' <= text[0] <= '9');
    }
}

/// Digits write one number, however it is counted.
proof fn lemma_number(text: Text)
    requires
        forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] <= '9',
    ensures
        number_of(text) == dec(text),
    decreases text.len(),
{
    if text.len() > 0 {
        lemma_number(text.drop_last());
        assert('0' <= text.last() <= '9');
    }
}

// A step.
/// How often a step stands for itself: what its `runs` says where that is more than once.
pub open spec fn runs_of(runs: Option<i64>) -> nat {
    match runs {
        Some(n) => if n > 1 {
            n as nat
        } else {
            1
        },
        None => 1,
    }
}

/// Whether a draft is step `n` as it is numbered: its name, its events, its key, how often it
/// stands where that is more than once, and nothing else.
pub open spec fn is_numbered(
    j: formal::Json,
    n: int,
    input: formal::Json,
    by: Seq<Term>,
    runs: Option<i64>,
) -> bool {
    &&& j is Object
    &&& get(j, "name"@) == Some(formal::Json::Str(name_of_step(n)))
    &&& get(j, "input"@) == Some(input)
    &&& get(j, "by"@) == Some(each_of(by))
    &&& get(j, "times"@) == match runs {
        Some(runs) if runs > 1 => Some(formal::Json::Int(runs as int)),
        _ => None,
    }
    &&& forall|k: Text|
        k != "name"@ && k != "input"@ && k != "by"@ && k != "times"@ ==> #[trigger] get(j, k)
            is None
}

/// Whether a step of the definition is step `n` of a sequence, `missing` or not.
pub open spec fn is_step_said(
    s: means::Step,
    n: int,
    input: formal::Json,
    by: Seq<Term>,
    runs: Option<i64>,
    missing: bool,
    holds: Option<Holds>,
) -> bool {
    &&& s.name == name_of_step(n)
    &&& says_plan(input, *s.input)
    &&& terms_say(each_of(by), s.by)
    &&& match holds {
        Some(holds) => s.condition matches Some(p) && forall|w: World, at: Scope| #[trigger]
            holds(w, at) == holds(w, at) && tells(w, p, at, holds(w, at)),
        None => s.condition is None,
    }
    &&& s.times == means::Choice::Set(runs_of(runs))
    &&& s.within is None
    &&& s.edge is None
    &&& s.forbid == missing
    &&& s.ties == if missing {
        Some(means::Choice::Set(StepTies::Apart))
    } else {
        None
    }
}

// The steps beside one.
/// The last step before step `n` that has an event.
pub open spec fn present_before(terms: Seq<Written>, n: int) -> Option<int>
    decreases n,
{
    if n <= 0 {
        None
    } else if !terms[n - 1].missing {
        Some(n - 1)
    } else {
        present_before(terms, n - 1)
    }
}

/// The first step from step `n` on that has one.
pub open spec fn present_from(terms: Seq<Written>, n: int) -> Option<int>
    decreases terms.len() - n,
{
    if n < 0 || n >= terms.len() {
        None
    } else if !terms[n].missing {
        Some(n)
    } else {
        present_from(terms, n + 1)
    }
}

/// A place of a step, as a whole number.
pub open spec fn place_of(at: Option<usize>) -> Option<int> {
    match at {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// The steps beside a missing event: the nearest before and after it that have an event.
pub open spec fn around(terms: Seq<Written>, n: int) -> Seq<Option<usize>> {
    seq![
        match present_before(terms, n) {
            Some(m) => Some(m as usize),
            None => None,
        },
        match present_from(terms, n) {
            Some(m) => Some(m as usize),
            None => None,
        },
    ]
}

/// What step `n` asks of its row beside the rows of the other steps: nothing where no column
/// breaks ties. A missing event is at another time than the events around it; any other step
/// can follow the last step before it that has an event.
pub open spec fn where_of(
    time: Text,
    tie: Option<Text>,
    open: Text,
    terms: Seq<Written>,
    n: int,
) -> Option<Holds> {
    match tie {
        None => None,
        Some(tie) => if terms[n].missing {
            Some(apart_from(time, around(terms, n)))
        } else {
            match present_before(terms, n) {
                Some(before) => Some(may_follow(time, tie, before, open)),
                None => None,
            }
        },
    }
}

/// Whether a draft step is another with what is asked of it beside the other steps: a
/// forbidden one also says so, and that no event of the time of a row beside it is between
/// them. Nothing else changes.
pub open spec fn is_asked(
    from: formal::Json,
    to: formal::Json,
    missing: bool,
    holds: Option<Holds>,
) -> bool {
    from is Object ==> {
        &&& to is Object
        &&& get(to, "forbid"@) == if missing {
            Some(formal::Json::Bool(true))
        } else {
            get(from, "forbid"@)
        }
        &&& get(to, "ties"@) == if missing {
            Some(StepTies::Apart.formal())
        } else {
            get(from, "ties"@)
        }
        &&& match holds {
            Some(holds) => get(to, "where"@) matches Some(v) && tells_always(v, holds),
            None => get(to, "where"@) == get(from, "where"@),
        }
        &&& forall|k: Text|
            k != "forbid"@ && k != "ties"@ && k != "where"@ ==> #[trigger] get(to, k) == get(
                from,
                k,
            )
    }
}

// The order.
/// A key of an order that goes up by a column.
pub open spec fn up_by(column: Text, missing: Place) -> means::OrderKey {
    means::OrderKey {
        by: means::Term::Field(column, None),
        dir: means::Choice::Set(Dir::Asc),
        missing: means::Choice::Set(missing),
    }
}

/// The time going up, and after it the column that breaks ties, the events without that
/// column where `untied` says.
pub open spec fn order_said(context: Context<'_>, untied: Place) -> Seq<means::OrderKey> {
    match tie_column(context) {
        Some(column) => seq![up_by(time_column(context), Place::First), up_by(column, untied)],
        None => seq![up_by(time_column(context), Place::First)],
    }
}

/// What is read of the order that is written is that.
pub proof fn lemma_order_said(of: Order, context: Context<'_>, untied: Place, o: means::Choice<Seq<means::OrderKey>>)
    requires
        says_order(of.formal(), o),
        of.0@.len() == order_said(context, untied).len(),
        forall|i: int| 0 <= i < of.0@.len() ==> is_key(#[trigger] of.0@[i], order_said(context, untied)[i]),
    ensures
        o == means::Choice::Set(order_said(context, untied)),
{
    lemma_order(of, o);
    let keys = o->Set_0;
    let said = order_said(context, untied);
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] == said[i] by {
        let k = of.0@[i];
        assert(is_key(k, said[i]));
        lemma_order_key(k, keys[i]);
        let dir = said[i].dir->Set_0;
        let missing = said[i].missing->Set_0;
        dir.lemma_reads();
        missing.lemma_reads();
        assert(says_term(k.0.formal(), keys[i].by));
    }
    assert(keys =~= said);
}

/// Whether a key of a draft is written as this key of an order.
pub open spec fn is_key(k: (Term, Choice<Dir>, Choice<Place>), says: means::OrderKey) -> bool {
    &&& forall|x: means::Term| #[trigger] says_term(k.0.formal(), x) ==> x == says.by
    &&& says.dir matches means::Choice::Set(dir) && k.1.formal() == dir.formal()
    &&& says.missing matches means::Choice::Set(missing) && k.2.formal() == missing.formal()
}

/// A column of another step's row has what that row holds.
pub proof fn lemma_side_gives(w: World, x: means::Term, at: Scope, name: Text, side: Text, v: Value)
    requires
        x == means::Term::Field(name, Some(side)),
        v == held(if at.of.contains_key(side) {
            at.of[side]
        } else {
            Seq::empty()
        }, name),
    ensures
        gives(w, x, at, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        lemma_field(w, name, Some(side), here);
    }
}

/// A test for equal times says false exactly when the module does not find them equal.
pub proof fn lemma_apart(w: World, p: means::Test, at: Scope, own: Value, other: Value)
    requires
        usual(p),
        p.op is Eq,
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        gives(w, p.test, at, own),
        p.values.len() == 1,
        gives(w, p.values[0], at, other),
    ensures
        tells(
            w,
            means::Predicate::Not(Box::new(means::Predicate::Test(p))),
            at,
            !is_same_time(w, own, other),
        ),
{
    reveal(tells);
    reveal(gives);
    let q = means::Predicate::Test(p);
    let not_q = means::Predicate::Not(Box::new(q));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, not_q, here) matches Ok(
        t,
    ) && (t is True <==> !is_same_time(w, own, other))) by {
        lemma_pred(w, q, here);
        lemma_pred(w, not_q, here);
        assert(alike(here.part(0), at));
        let values = nth_term(w, p.values, here.part(1));
        lemma_each(1, values);
        assert(alike(here.part(1).part(0), at));
        assert(values(0) is Ok);
        let of = each(1, values)->Ok_0;
        assert(values(0) == Ok::<Value, Stop>(of[0]));
        assert(of =~= seq![other]);
        lemma_same_test(w, p, own, seq![other]);
    }
}

/// A test that has the options of the usual test for equal values gives what that one
/// gives, which is never unknown.
proof fn lemma_same_test(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual(p),
        p.op is Eq,
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
    ensures
        test(w.env, w.module.tokenizers, p, v, values) == test(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            v,
            values,
        ),
        !(test(w.env, w.module.tokenizers, p, v, values) is Unknown),
{
    hide(compare);
    hide(any);
    hide(all);
    reveal(test);
    let same = plain(means::Op::Eq, Case::Exact);
    let own = w.module.tokenizers;
    let matching = |t: Value|
        {
            let each = compared_with(values, Elements::Any).map_values(
                |v: Value| compare(w.env, own, p, t, v),
            );
            if taken(w.env, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let other = |t: Value|
        {
            let each = compared_with(values, Elements::Any).map_values(
                |v: Value| compare(w.env, own, same, t, v),
            );
            if taken(w.env, same.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|t: Value| #[trigger] matching(t) == other(t) by {
        lemma_same_compare(w, p, same, t, compared_with(values, Elements::Any));
    }
    assert(matching =~= other);
}

/// Two tests with the same options of a comparison compare alike.
proof fn lemma_same_compare(w: World, p: means::Test, q: means::Test, t: Value, against: Seq<Value>)
    requires
        p.case == q.case,
        p.op == q.op,
        p.convert == q.convert,
    ensures
        against.map_values(|b: Value| compare(w.env, w.module.tokenizers, p, t, b))
            == against.map_values(|b: Value| compare(w.env, w.module.tokenizers, q, t, b)),
{
    assert(against.map_values(|b: Value| compare(w.env, w.module.tokenizers, p, t, b))
        =~= against.map_values(|b: Value| compare(w.env, w.module.tokenizers, q, t, b)));
}

/// That both a column of the row and the same column of another step's row have a value.
pub proof fn lemma_both_there(
    w: World,
    p: means::Predicate,
    at: Scope,
    of: Seq<Predicate>,
    own: Term,
    theirs: Term,
    name: Text,
    side: Text,
    a: Value,
    b: Value,
)
    requires
        p matches means::Predicate::All(ps) && ps.len() == 2 && of.len() == 2 && says(
            of[0].formal(),
            ps[0],
        ) && says(of[1].formal(), ps[1]),
        forall|q: means::Predicate| #[trigger]
            says(of[0].formal(), q) ==> (q matches means::Predicate::Present(x, empty)
                && says_term(own.formal(), x) && empty == means::Choice::Set(false)),
        forall|q: means::Predicate| #[trigger]
            says(of[1].formal(), q) ==> (q matches means::Predicate::Present(x, empty)
                && says_term(theirs.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(own.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(theirs.formal(), x) ==> x == means::Term::Field(name, Some(side)),
        a == held(at.row, name),
        b == held(if at.of.contains_key(side) {
            at.of[side]
        } else {
            Seq::empty()
        }, name),
    ensures
        tells(w, p, at, there(a) && there(b)),
{
    let ps = p->All_0;
    let x = ps[0]->Present_0;
    let y = ps[1]->Present_0;
    assert(says(of[0].formal(), ps[0]));
    assert(says(of[1].formal(), ps[1]));
    lemma_plain_gives(w, x, at, a);
    lemma_side_gives(w, y, at, name, side, b);
    lemma_present_tells(w, x, at, a);
    lemma_present_tells(w, y, at, b);
    let hold = seq![there(a), there(b)];
    assert(tells(w, ps[0], at, hold[0]));
    assert(tells(w, ps[1], at, hold[1]));
    lemma_all_tells(w, ps, at, hold);
    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (there(a) && there(b))) by {
        if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
            assert(hold[0] && hold[1]);
        }
    }
}

/// A step with a condition asks it, and nothing else changes.
pub proof fn lemma_asked_only(from: formal::Json, meets: formal::Json, to: formal::Json)
    requires
        put_in(from, "where"@, meets, to),
    ensures
        forall|holds: Holds|
            tells_always(meets, holds) ==> #[trigger] is_asked(from, to, false, Some(holds)),
{
    reveal_strlit("where");
    reveal_strlit("forbid");
    reveal_strlit("ties");
    assert("where"@[0] == 'w' && "forbid"@[0] == 'f' && "ties"@[0] == 't');
}

/// A forbidden step with its own `ties` asks nothing yet.
pub proof fn lemma_asked_forbidden(from: formal::Json, one: formal::Json, two: formal::Json, to: formal::Json)
    requires
        put_in(from, "forbid"@, formal::Json::Bool(true), one),
        put_in(one, "ties"@, StepTies::Apart.formal(), two),
    ensures
        to == two ==> is_asked(from, to, true, None),
        from is Object ==> two is Object,
{
    reveal_strlit("where");
    reveal_strlit("forbid");
    reveal_strlit("ties");
    assert("where"@[0] == 'w' && "forbid"@[0] == 'f' && "ties"@[0] == 't');
}

/// And with a condition after, it asks that.
pub proof fn lemma_asked_only_after(from: formal::Json, two: formal::Json, meets: formal::Json, to: formal::Json, holds: Holds)
    requires
        is_asked(from, two, true, None),
        put_in(two, "where"@, meets, to),
        tells_always(meets, holds),
    ensures
        is_asked(from, to, true, Some(holds)),
{
    reveal_strlit("where");
    reveal_strlit("forbid");
    reveal_strlit("ties");
    assert("where"@[0] == 'w' && "forbid"@[0] == 'f' && "ties"@[0] == 't');
}

/// The members a new step has, with `times` put in where it stands more than once.
pub proof fn lemma_numbered(
    first: formal::Json,
    r: formal::Json,
    n: int,
    input: formal::Json,
    by: Seq<Term>,
    runs: Option<i64>,
)
    requires
        first == formal::Json::Object(
            seq![
                ("name"@, formal::Json::Str(name_of_step(n))),
                ("input"@, input),
                ("by"@, each_of(by)),
            ],
        ),
        match runs {
            Some(runs) if runs > 1 => put_in(first, "times"@, formal::Json::Int(runs as int), r),
            _ => r == first,
        },
    ensures
        is_numbered(r, n, input, by, runs),
{
    letters!["name" "input" "by" "times"];
    assert("name"@[0] == 'n' && "input"@[0] == 'i' && "by"@[0] == 'b' && "times"@[0] == 't');
    let of = first->Object_0;
    lemma_absent(of);
    lemma_under(of, "name"@, 0);
    lemma_under(of, "input"@, 1);
    lemma_under(of, "by"@, 2);
    lemma_under(of, "times"@, -1);
    assert forall|k: Text| #[trigger] get(first, k) == member(of, k) by {}
    assert(get(first, "name"@) == member(of, "name"@));
    assert(get(first, "input"@) == member(of, "input"@));
    assert(get(first, "by"@) == member(of, "by"@));
    assert(get(first, "times"@) == member(of, "times"@));
}

/// What is read of a step that was numbered and then asked what it asks beside the others.
pub proof fn lemma_step_said(
    step: formal::Json,
    r: formal::Json,
    n: int,
    input: formal::Json,
    by: Seq<Term>,
    runs: Option<i64>,
    missing: bool,
    holds: Option<Holds>,
    s: means::Step,
)
    requires
        is_numbered(step, n, input, by, runs),
        is_asked(step, r, missing, holds),
        says_step(r, s),
    ensures
        is_step_said(s, n, input, by, runs, missing, holds),
{
    letters!["name" "input" "by" "times" "where" "within" "edge" "forbid" "ties" "from" "open"];
    assert("name"@[0] == 'n' && "input"@[0] == 'i' && "by"@[0] == 'b' && "where"@[0] == 'w');
    assert("times"@[0] == 't' && "ties"@[0] == 't' && "times"@[2] == 'm' && "ties"@[2] == 'e');
    assert("edge"@[0] == 'e' && "forbid"@[0] == 'f' && "within"@[1] == 'i' && "where"@[1] == 'h');
    lemma_step_says(r, s);
    assert(get(r, "name"@) == get(step, "name"@));
    assert(get(r, "input"@) == get(step, "input"@));
    assert(get(r, "by"@) == get(step, "by"@));
    assert(get(r, "times"@) == get(step, "times"@));
    assert(get(r, "within"@) == get(step, "within"@));
    assert(get(r, "edge"@) == get(step, "edge"@));
    assert(get(step, "where"@) is None);
    assert(get(step, "forbid"@) is None);
    assert(get(step, "ties"@) is None);
    assert(get(step, "within"@) is None);
    assert(get(step, "edge"@) is None);
    if let Some(runs) = runs {
        if runs > 1 {
            reveal(form::count);
            let v = formal::Json::Int(runs as int);
            assert(!has_key(v, "from"@) && !has_key(v, "open"@));
        }
    }
    if missing {
        StepTies::Apart.lemma_reads();
        assert(get(r, "ties"@) == Some(StepTies::Apart.formal()));
    }
    if let Some(holds) = holds {
        let v = get(r, "where"@)->0;
        let p = s.condition->0;
        assert(says(v, p));
        assert forall|w: World, at: Scope| #[trigger]
            holds(w, at) == holds(w, at) && tells(w, p, at, holds(w, at)) by {}
    } else {
        assert(get(r, "where"@) is None);
    }
}

} // verus!
