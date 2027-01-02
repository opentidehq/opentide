//! What the aggregates that `outcome` writes are read as, and what they give of the rows of a
//! group: what the pages say that the function gives of the rows (`is_total`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::aggs::PAST_HALF;
#[cfg(verus_keep_ghost)]
use super::fits::has_own;
#[cfg(verus_keep_ghost)]
use super::having::{all_have, has_event, has_some, have_ids, is_owned, may_miss};
#[cfg(verus_keep_ghost)]
use super::kinds::without_fields;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes;
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Value as _};
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Duration, Unknown};
#[cfg(verus_keep_ghost)]
use crate::form::{Json, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_amount;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, constant_says, each, says_function, term_opens, terms_say};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, opens};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::alike;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_any_tells, lemma_literal_tells, lemma_present_tells, tells, there, true_when,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_known, lemma_moved_gives, moves, second, value_in};
#[cfg(verus_keep_ghost)]
use crate::words::Kind as Kind_;
#[cfg(verus_keep_ghost)]
use crate::words::Method;
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::aggregated;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Fate;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Stop;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, is_order, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, fits as in_range};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Part};
#[cfg(verus_keep_ghost)]
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::depths::{lemma_alike_at, lemma_shallower, shallow};
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value, lemma_placed_worth, lemma_same_ready, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{value, value_in as meant};
#[cfg(verus_keep_ghost)]
use super::{Ctx as Level, Lowering};

#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::{argument, cap, column, is_total, zeros_left_out};
#[cfg(verus_keep_ghost)]
use super::needs::reads_every;
#[cfg(verus_keep_ghost)]
use super::totals::{are_single, is_agg_of, is_same, lemma_names, lemma_total};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Aggregate, From, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, by_whom, lemma_aggregate_says, lemma_count, lemma_set, says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, plainly, put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::is_said;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::{OfOne, Over};

verus! {

/// The column of the aggregate with a number.
pub open spec fn agg_column(made: nat) -> Text {
    "$agg."@ + decimal(made)
}

/// Two numbers name two columns.
pub proof fn lemma_agg_columns(one: nat, other: nat)
    requires
        agg_column(one) == agg_column(other),
    ensures
        one == other,
{
    let lead = "$agg."@;
    assert(decimal(one) =~= agg_column(one).skip(lead.len() as int));
    assert(decimal(other) =~= agg_column(other).skip(lead.len() as int));
    lemma_decimal(one);
    lemma_decimal(other);
}

// ---- The microsecond
/// A time at the resolution of `earliest` and `latest`, as the pages have it.
pub open spec fn to_the_microsecond(e: Env, v: Value) -> Value {
    outcomes::to_microseconds(e, v)
}

/// A missing value, or a time with room for the rounding: as every time of an event has, which
/// is a number of nanoseconds far from either end of 64 bits.
pub open spec fn is_moment(v: Value) -> bool {
    v is Missing || v is Time && in_range(v->Time_0 - 1_000) && in_range(v->Time_0 + 500)
}

/// Half a microsecond later.
pub open spec fn half_more(v: Value) -> Value {
    match v {
        Value::Time(n) => Value::Time(n + 500),
        _ => v,
    }
}

/// The start of its microsecond.
pub open spec fn cut_down(v: Value) -> Value {
    match v {
        Value::Time(n) => Value::Time(n / 1_000 * 1_000),
        _ => v,
    }
}

/// The name under which the rounding is open.
pub proof fn lemma_microsecond_round(id: Text)
    requires
        id == "yaral"@ + seq![':'] + "microsecond_round"@,
    ensures
        id == "yaral:microsecond_round"@,
{
    letters!["yaral" "microsecond_round" "yaral:microsecond_round"];
    assert(id =~= "yaral:microsecond_round"@);
}

/// A field is worth what its column holds.
pub(super) proof fn lemma_field_worth(w: World, of: Term, at: Scope, name: Text, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        gives(w, means::Term::Field(name, None), at, v),
    ensures
        worth(w, of, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {}
}

/// The sum of a time and half a microsecond.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_half_more(
    w: World,
    r: Term,
    args: Seq<Term>,
    length: Term,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        args.len() == 2,
        args[0].formal() == of.formal(),
        dressed(args[1].formal(), length.formal()),
        plainly(length.formal()),
        forall|x: means::Term| #[trigger]
            says_term(length.formal(), x) ==> (x matches means::Term::Const(c) && constant_says(
                Constant::Duration(Duration(500)).says(),
                c,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("add"@, each(args)), f)),
        worth(w, of, at, v),
        is_moment(v),
    ensures
        worth(w, r, at, half_more(v)),
{
    letters!["add" "type_of" "subtract"];
    let half = Value::Duration(500);
    assert(value_in(Constant::Duration(Duration(500))) == Some(half));
    lemma_constant_worth(w, Constant::Duration(Duration(500)), length, at);
    lemma_placed_worth(w, args[1], length, at, half);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        half_more(v),
    ) by {
        let xs = x->Call_1;
        lemma_known("add"@, each(args), x->Call_0);
        assert(worth(w, args[0], at, v));
        lemma_arguments_give(w, args, xs, at, seq![v, half]);
        assert(gives(w, xs[0], at, seq![v, half][0]));
        assert(gives(w, xs[1], at, seq![v, half][1]));
        lemma_moved_gives(w, true, xs, at, v, half);
        assert(moves(true, v, half) == half_more(v));
    }
}

/// A `bin` of a time by a microsecond from 1970 is the start of its microsecond.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cut(
    w: World,
    one: formal::Json,
    two: formal::Json,
    three: Term,
    long: formal::Json,
    of: Term,
    from: Term,
    at: Scope,
    v: Value,
)
    requires
        one == call_json("bin"@, each(seq![of])),
        long == Duration(1_000).formal(),
        put_in(one, "width"@, long, two),
        put_in(two, "origin"@, from.formal(), three.formal()),
        from.formal() is Object,
        worth(w, of, at, v),
        worth(w, from, at, Value::Time(0)),
        v is Missing || v is Time && in_range(v->Time_0 - 1_000) && in_range(v->Time_0 + 0),
    ensures
        worth(w, three, at, cut_down(v)),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box"
        "open" "args" "lists" "width" "origin" "part" "zone" "lower" "upper" "length" "substring"
        "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract"
        "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least"
        "greatest" "coalesce" "bin"];
    let args = seq![of];
    lemma_calls("bin"@, each(args));
    lemma_option(one, "bin"@, each(args), "width"@, long, two);
    lemma_option(two, "bin"@, each(args), "origin"@, from.formal(), three.formal());
    assert forall|x: means::Term| #[trigger] says_term(three.formal(), x) implies gives(
        w,
        x,
        at,
        cut_down(v),
    ) by {
        let deep = lemma_called(three.formal(), "bin"@, each(args), x);
        reveal(form::function_form);
        reveal(form::bin_form);
        let readers = form::readers(deep);
        assert(form::bin_form(readers, three.formal()) is Some);
        let width = Duration(1_000);
        let c = form::amount(long);
        assert(get(three.formal(), "width"@) == Some(long));
        assert(c is Some);
        lemma_amount(width, c->0);
        assert(c->0 == means::Choice::Set(Value::Duration(1_000)));
        let o = (readers.term)(from.formal())->0;
        assert(get(three.formal(), "origin"@) == Some(from.formal()));
        assert((readers.term)(from.formal()) is Some);
        assert(says_term(from.formal(), o)) by {
            reveal(says_term);
        }
        assert(each(args)->List_0[0] == of.formal());
        let f = x->Call_0;
        let xs = x->Call_1;
        assert(xs.len() == 1);
        assert(says_term(of.formal(), xs[0]));
        assert(gives(w, xs[0], at, v));
        assert(gives(w, o, at, Value::Time(0)));
        lemma_binned(w, f, xs[0], o, at, v);
        assert(xs =~= seq![xs[0]]);
        assert(x == means::Term::Call(f, xs, false));
    }
}

/// `bin` of a second from the epoch.
spec fn by_second(o: Box<means::Term>) -> means::Function {
    means::Function::Bin { width: means::Choice::Set(Value::Duration(1_000)), origin: Some(o) }
}

/// The function of a time is the calendar's `bin`.
#[verifier::spinoff_prover]
proof fn lemma_second_of(
    e: Env,
    o: Box<means::Term>,
    inner: spec_fn(int, Value) -> Fate<Value>,
    v: Value,
)
    requires
        inner(0, v) == Ok::<Value, Stop>(Value::Time(0)),
    ensures
        function(e, by_second(o), seq![v], inner) == Ok::<Value, Stop>(
            opentide_semantics::number::bin(v, Value::Duration(1_000), Value::Time(0)),
        ),
{
    reveal(function);
    assert(seq![v][0] == v);
}

/// It cuts a time down to its second, and gives nothing of nothing.
#[verifier::spinoff_prover]
proof fn lemma_by_second(
    e: Env,
    o: Box<means::Term>,
    inner: spec_fn(int, Value) -> Fate<Value>,
    v: Value,
)
    requires
        forall|u: Value| #[trigger] inner(0, u) == Ok::<Value, Stop>(Value::Time(0)),
        v is Missing || v is Time && in_range(v->Time_0 - 1_000) && in_range(v->Time_0 + 0),
    ensures
        call(e, by_second(o), seq![v], false, inner) == Ok::<Value, Stop>(cut_down(v)),
{
    reveal(call);
    let f = by_second(o);
    let args = seq![v];
    assert(args.map_values(|v: Value| one(v)) =~= args);
    assert(args[0] == v);
    assert(some_missing(args) <==> v is Missing);
    assert(!some_list(args, 0));
    if v is Time {
        let n = v->Time_0;
        assert(n / 1_000 * 1_000 <= n && n - 1_000 < n / 1_000 * 1_000) by (nonlinear_arith);
        lemma_second_of(e, o, inner, v);
    }
}

/// What the module's `bin` of that width and origin gives.
#[verifier::spinoff_prover]
proof fn lemma_binned(
    w: World,
    f: means::Function,
    x: means::Term,
    o: means::Term,
    at: Scope,
    v: Value,
)
    requires
        f matches means::Function::Bin { width, origin } && (width == means::Choice::Set(
            Value::Duration(1_000),
        ) && (origin matches Some(from) && *from == o)),
        gives(w, x, at, v),
        gives(w, o, at, Value::Time(0)),
        v is Missing || v is Time && in_range(v->Time_0 - 1_000) && in_range(v->Time_0 + 0),
    ensures
        gives(w, means::Term::Call(f, seq![x], false), at, cut_down(v)),
{
    assert forall|here: Scope| #[trigger] alike(here, at) implies call(
        w.env,
        f,
        seq![v],
        false,
        inner_of(w, f, here),
    ) == Ok::<Value, Stop>(cut_down(v)) by {
        reveal(gives);
        assert(term(w, o, here) matches Ok(u) && u == Value::Time(0));
        let inner = inner_of(w, f, here);
        assert forall|u: Value| #[trigger] inner(0, u) == Ok::<Value, Stop>(Value::Time(0)) by {}
        assert(f == by_second(f->Bin_origin->0));
        lemma_by_second(w.env, f->Bin_origin->0, inner, v);
    }
    assert(seq![x].len() == seq![v].len());
    lemma_call_gives(w, f, seq![x], at, seq![v], cut_down(v));
}

/// An open term of two is worth what the one that is taken is.
pub(super) proof fn lemma_either(
    w: World,
    r: Term,
    why: Unknown,
    one: Term,
    other: Term,
    at: Scope,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                one.formal(),
                other.formal(),
            )),
        worth(
            w,
            if second(w.env, why.name()) {
                other
            } else {
                one
            },
            at,
            v,
        ),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let open = x->Open_0;
        lemma_open_term_taken(w, open, at, v);
    }
}

// ---- The rows that are left out
/// The inputs that share a placeholder.
pub(super) open spec fn shared(l: Lowering, name: Text) -> Set<usize> {
    match l.placeholders.at(name) {
        Some(found) => found.inputs@.to_set(),
        None => Set::empty(),
    }
}

/// Whether each of some inputs has events with an id of their own.
pub(super) open spec fn owned(l: Lowering, of: Set<usize>) -> bool {
    forall|i: usize| #[trigger]
        of.contains(i) ==> i < l.inputs@.len() && has_own(l.inputs@[i as int].source)
}

/// Whether what shares a placeholder are events with an id, so that a row says which it has.
pub(super) open spec fn shared_have_ids(l: Lowering, name: Text) -> bool {
    btree_set_inv(&l.optional) && owned(l, shared(l, name))
}

/// Whether a row has each event that shares a placeholder and may be absent.
pub(super) open spec fn shared_there(l: Lowering, row: Record, name: Text) -> bool {
    forall|i: usize| #[trigger]
        shared(l, name).contains(i) && l.optional@.contains(i) ==> has_event(l, row, i as int)
}

/// What is open of the rows without an event that shares a placeholder (`absent_shared`):
/// whether only the rows that have each such event count, or every row.
pub(super) open spec fn is_shared_open(l: Lowering, r: Predicate, name: Text) -> bool {
    exists|why: Unknown, there: Predicate, always: Predicate|
        #![trigger is_open_of(r, why, there, always)]
        {
            &&& is_open_of(r, why, there, always)
            &&& why.name() == l.profile.says().language + seq![':'] + "absent_shared"@
            &&& forall|w: World, s: Scope| #[trigger]
                true_when(w, there, s, shared_there(l, s.row, name))
            &&& forall|w: World, s: Scope| #[trigger] true_when(w, always, s, true)
        }
}

// ---- The second aggregate of a function
/// Whether the second argument of a function says to leave zeros out.
pub(super) open spec fn skips_zeros(name: Text, args: Seq<(Option<&str>, &Part)>) -> bool {
    (name == "window.avg"@ || name == "window.median"@ || name == "window.range"@) && args.len()
        == 2 && args[1].1.is == Kind::Bool(true)
}

/// Whether a condition asks both of two.
pub(super) open spec fn are_both(both: Predicate, one: Predicate, other: Predicate) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(both.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
            seq![one, other],
            ps,
        ))
}

/// Whether an aggregate is `base` with, as its condition, what there is of two predicates.
pub(super) open spec fn is_only(
    r: formal::Json,
    base: formal::Json,
    zeros: Option<Predicate>,
    there: Option<Predicate>,
) -> bool {
    match (zeros, there) {
        (Some(zeros), Some(there)) => exists|both: Predicate|
            #![trigger are_both(both, zeros, there)]
            are_both(both, zeros, there) && put_in(base, "where"@, both.formal(), r),
        (Some(one), None) => put_in(base, "where"@, one.formal(), r),
        (None, Some(one)) => put_in(base, "where"@, one.formal(), r),
        (None, None) => r == base,
    }
}

/// The same, where the first says that no zero is read, there exactly where the function skips
/// zeros, and the second that the row is none left out for an absent event.
#[verifier::prophetic]
pub(super) open spec fn is_of_two(
    l: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    base: formal::Json,
    r: formal::Json,
    zeros: Option<Predicate>,
    there: Option<Predicate>,
) -> bool {
    &&& is_only(r, base, zeros, there)
    &&& zeros is Some == skips_zeros(name, args)
    &&& there matches Some(p) ==> says_left_out(l, p, base)
    &&& leaves_none(l) ==> there is None
}

/// An aggregate that reads of the rows what the first one of its function reads.
#[verifier::prophetic]
pub(super) open spec fn is_second(
    l: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    base: formal::Json,
    r: formal::Json,
) -> bool {
    exists|zeros: Option<Predicate>, there: Option<Predicate>| #[trigger]
        is_of_two(l, name, args, base, r, zeros, there)
}

/// The same of what is written for a column and an aggregate, at its place.
#[verifier::prophetic]
pub(super) open spec fn is_beside(
    l: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    column: Text,
    agg: Agg,
    r: formal::Json,
) -> bool {
    exists|base: formal::Json|
        #![trigger dressed(base, aggregate_json(column, agg))]
        dressed(base, aggregate_json(column, agg)) && is_second(l, name, args, base, r)
}

/// Whether a term reads a column.
pub(super) open spec fn reads_column(of: Term, column: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means::Term::Field(column, None)
}

/// Whether a term has the value of an argument that the pages give it on a joined row, as it
/// was read by a lowering that went on from one to another.
pub(super) open spec fn was_read(
    was: Lowering,
    is: Lowering,
    of: Term,
    part: Part,
    depth: nat,
) -> bool {
    covered(part, depth) ==> gives_value(was, is, of, part, Level::Above, depth)
}

/// The same with the lowering that it left.
pub(super) open spec fn is_read(was: Lowering, of: Term, part: Part, depth: nat) -> bool {
    exists|is: Lowering| #[trigger] was_read(was, is, of, part, depth)
}

/// A condition of both, at its place, asks both.
pub(super) proof fn lemma_both(placed: Predicate, bare: Predicate, one: Predicate, other: Predicate)
    requires
        dressed(placed.formal(), bare.formal()),
        forall|p: means::Predicate| #[trigger]
            says(bare.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![one, other],
                ps,
            )),
    ensures
        are_both(placed, one, other),
{
    assert forall|p: means::Predicate| #[trigger] says(placed.formal(), p) implies (
    p matches means::Predicate::All(ps) && each_says(seq![one, other], ps)) by {
        lemma_dressed(placed.formal(), bare.formal(), p);
    }
}

/// A field at its place reads its column.
pub(super) proof fn lemma_column_read(placed: Term, field: Term, column: Text)
    requires
        dressed(placed.formal(), field.formal()),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
    ensures
        reads_column(placed, column),
{
    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies x
        == means::Term::Field(column, None) by {
        lemma_dressed_term(placed.formal(), field.formal(), x);
    }
}

/// An aggregate at its place, with the condition of a second one.
pub(super) proof fn lemma_beside(
    l: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    column: Text,
    agg: Agg,
    base: formal::Json,
    r: formal::Json,
)
    requires
        dressed(base, aggregate_json(column, agg)),
        is_second(l, name, args, base, r),
    ensures
        is_beside(l, name, args, column, agg, r),
{
}

/// Whether an aggregate is the value just past half of the ranks, by nearest rank.
pub(super) open spec fn is_past_half(agg: Agg, of: Term, half: Json, by: Choice<Method>) -> bool {
    &&& agg == Agg::Percentile(of, half, by)
    &&& half.kind == opentide_mir::Kind::Real(PAST_HALF)
    &&& by.formal() == Method::Nearest.formal()
}

/// Which columns are being made says nothing of what an aggregate reads of the rows.
pub(super) proof fn lemma_second_aside(
    was: Lowering,
    is: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    base: formal::Json,
    r: formal::Json,
)
    requires
        is_second(was, name, args, base, r),
        is.optional == was.optional,
        is.inputs == was.inputs,
        is.profile == was.profile,
    ensures
        is_second(is, name, args, base, r),
{
    let (zeros, there) = choose|zeros: Option<Predicate>, there: Option<Predicate>| #[trigger]
        is_of_two(was, name, args, base, r, zeros, there);
    if let Some(p) = there {
        let sets = choose|sets: Seq<BTreeSet<usize>>| #[trigger] for_sets(was, p, base, sets);
        assert(for_sets(is, p, base, sets)) by {
            let read = read_by(sets);
            assert(kept_sets(is, sets) == kept_sets(was, sets));
            assert(owned(is, read) == owned(was, read));
            assert(all_tables(is, read) == all_tables(was, read));
            if kept_sets(was, sets) && owned(was, read) && !all_tables(was, read) {
                assert(is_left_out(was, p, base, read));
                let (why, always, other) = choose|why: Unknown, always: Predicate, other: Predicate|

                    #![trigger is_open_of(p, why, always, other)]
                    {
                        &&& is_open_of(p, why, always, other)
                        &&& why.name() == was.profile.says().language + seq![':'] + "absent_values"@
                        &&& forall|w: World, s: Scope| #[trigger] true_when(w, always, s, true)
                        &&& left_sides(was, other, base, read)
                    };
                lemma_sides_aside(was, is, other, base, read);
                assert(is_open_of(p, why, always, other));
            }
        }
        assert(says_left_out(is, p, base));
    }
    assert(is_of_two(is, name, args, base, r, zeros, there));
}

/// The same of the side that leaves rows out.
proof fn lemma_sides_aside(
    was: Lowering,
    is: Lowering,
    other: Predicate,
    total: formal::Json,
    read: Set<usize>,
)
    requires
        left_sides(was, other, total, read),
        is.optional == was.optional,
        is.inputs == was.inputs,
    ensures
        left_sides(is, other, total, read),
{
    assert forall|row: Record| #[trigger]
        has_one_of(is, row, read) == has_one_of(was, row, read) by {
        assert(may_miss(is, read) == may_miss(was, read));
        assert forall|i: usize| #[trigger]
            has_event(is, row, i as int) == has_event(was, row, i as int) by {}
        assert(has_some(is, row, read) == has_some(was, row, read));
    }
    match get(total, "of"@) {
        None => {
            assert forall|w: World, s: Scope| #[trigger]
                true_when(w, other, s, has_one_of(is, s.row, read)) by {
                assert(true_when(w, other, s, has_one_of(was, s.row, read)));
            }
        },
        Some(j) => {
            let (of, nulled) = choose|of: Json, nulled: Json|
                #![trigger call_ensures(without_fields, (&of,), nulled)]
                json(of) == j && call_ensures(without_fields, (&of,), nulled) && forall|
                    w: World,
                    s: Scope,
                    v: Value,
                | #[trigger]
                    worth_json(w, json(nulled), s, v) ==> true_when(
                        w,
                        other,
                        s,
                        has_one_of(was, s.row, read) || there_is(v),
                    );
            assert forall|w: World, s: Scope, v: Value| #[trigger]
                worth_json(w, json(nulled), s, v) implies true_when(
                w,
                other,
                s,
                has_one_of(is, s.row, read) || there_is(v),
            ) by {
                assert(true_when(w, other, s, has_one_of(was, s.row, read) || there_is(v)));
            }
        },
    }
}

/// A term read by a lowering that differs in what is being made is read by the one before too.
pub(super) proof fn lemma_read_from(
    was: Lowering,
    taken: Lowering,
    is: Lowering,
    of: Term,
    part: Part,
    depth: nat,
)
    requires
        grows(was, taken) && grows(taken, was),
        covered(part, depth) ==> gives_value(taken, is, of, part, Level::Above, depth),
        proved_in(was) == proved_in(taken),
    ensures
        is_read(was, of, part, depth),
{
    assert(was_read(was, is, of, part, depth)) by {
        if covered(part, depth) && proved_in(was) {
            lemma_grows_on(was, taken, is);
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(is, Level::Above, q, w, s), meant(q, part, depth, None)]
                fits(is, Level::Above, q, w, s) && ready(
                    was,
                    Level::Above,
                    q,
                    part,
                    depth,
                ) implies worth(w, of, s, meant(q, part, depth, None)) by {
                lemma_same_ready(was, taken, Level::Above, q, part, depth);
            }
        }
    }
}

/// What `window.range` adds: under a column of its own, which the term reads, the greatest of
/// the first argument, over the rows that the first aggregate reads.
#[verifier::prophetic]
pub(super) open spec fn adds_greatest(
    was: Lowering,
    is: Lowering,
    args: Seq<(Option<&str>, &Part)>,
    term: Term,
    made: formal::Json,
    depth: nat,
) -> bool {
    exists|column: Text, of: Term|
        #![trigger reads_column(term, column), is_read(was, of, *args[0].1, depth + 1)]
        {
            &&& is_beside(is, "window.range"@, args, column, Agg::Max(of), made)
            &&& reads_column(term, column)
            &&& is_read(was, of, *args[0].1, depth + 1)
        }
}

/// What `window.median` adds: the same, of the value just past half of the ranks.
#[verifier::prophetic]
pub(super) open spec fn adds_upper_median(
    was: Lowering,
    is: Lowering,
    args: Seq<(Option<&str>, &Part)>,
    term: Term,
    made: formal::Json,
    depth: nat,
) -> bool {
    exists|column: Text, of: Term, half: Json, by: Choice<Method>, agg: Agg|
        #![trigger reads_column(term, column), is_past_half(agg, of, half, by), is_read(was, of, *args[0].1, depth + 1)]
        {
            &&& is_past_half(agg, of, half, by)
            &&& is_beside(is, "window.median"@, args, column, agg, made)
            &&& reads_column(term, column)
            &&& is_read(was, of, *args[0].1, depth + 1)
        }
}

// ---- What is read of the columns
/// The zero that stands for a group that has only zeros.
pub(super) open spec fn nought_of(float: bool) -> Value {
    if float {
        Value::Real(0.0f64.to_bits_spec())
    } else {
        Value::Int(0)
    }
}

/// What is read of a column: a float where `float`, and zero for nothing where zeros are left
/// out, as the aggregate of none of them has nothing.
pub(super) open spec fn read_as(float: bool, ignores: bool, v: Value) -> Value {
    let read = if float {
        as_kind(v, Kind_::Real, None)
    } else {
        v
    };
    if ignores && read is Missing {
        nought_of(float)
    } else {
        read
    }
}

/// `window.range` of a least and a greatest value: the two as a list, a missing one left out.
pub(super) open spec fn range_of(ignores: bool, least: Value, greatest: Value) -> Value {
    Value::List(present(seq![read_as(true, ignores, least), read_as(true, ignores, greatest)]))
}

/// `window.median` of the two middle values: the one that is picked.
pub(super) open spec fn median_of(e: Env, ignores: bool, lower: Value, upper: Value) -> Value {
    read_as(
        true,
        ignores,
        if second(e, "yaral:median_pick"@) {
            upper
        } else {
            lower
        },
    )
}

/// Whether a function makes a second aggregate: one of the two, of an argument, among
/// aggregates.
pub(super) open spec fn makes_two(
    l: Lowering,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
) -> bool {
    (name == "window.range"@ || name == "window.median"@) && args.len() > 0 && l.aggregating is Some
}

/// Whether a term is what is read of one column alone.
pub(super) open spec fn reads_alone(r: Term, column: Text, name: Text, ignores: bool) -> bool {
    forall|w: World, s: Scope, v: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v)]
        gives(w, means::Term::Field(column, None), s, v) && !(v is List) ==> worth(
            w,
            r,
            s,
            read_as(name == "window.range"@ || name == "window.median"@, ignores, v),
        )
}

/// Whether a term is the range of a column and of what another term reads.
pub(super) open spec fn is_range_of(r: Term, column: Text, ignores: bool, other: Term) -> bool {
    forall|w: World, s: Scope, v: Value, u: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v), worth(w, other, s, u)]
        gives(w, means::Term::Field(column, None), s, v) && worth(w, other, s, u) && !(v is List)
            && !(u is List) ==> worth(w, r, s, range_of(ignores, v, u))
}

/// The same of the median.
pub(super) open spec fn is_median_of(r: Term, column: Text, ignores: bool, other: Term) -> bool {
    forall|w: World, s: Scope, v: Value, u: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v), worth(w, other, s, u)]
        gives(w, means::Term::Field(column, None), s, v) && worth(w, other, s, u) && !(v is List)
            && !(u is List) ==> worth(w, r, s, median_of(w.env, ignores, v, u))
}

/// What `window.range` reads: its column and, as `other` reads it, the greatest that it adds.
#[verifier::prophetic]
pub(super) open spec fn reads_range(
    was: Lowering,
    is: Lowering,
    r: Term,
    column: Text,
    args: Seq<(Option<&str>, &Part)>,
    ignores: bool,
    made: formal::Json,
    depth: nat,
) -> bool {
    exists|other: Term|
        #![trigger is_range_of(r, column, ignores, other)]
        adds_greatest(was, is, args, other, made, depth) && is_range_of(r, column, ignores, other)
}

/// The same of `window.median`, which adds the upper of the two middle values.
#[verifier::prophetic]
pub(super) open spec fn reads_median(
    was: Lowering,
    is: Lowering,
    r: Term,
    column: Text,
    args: Seq<(Option<&str>, &Part)>,
    ignores: bool,
    made: formal::Json,
    depth: nat,
) -> bool {
    exists|other: Term|
        #![trigger is_median_of(r, column, ignores, other)]
        adds_upper_median(was, is, args, other, made, depth) && is_median_of(
            r,
            column,
            ignores,
            other,
        )
}

/// What is read of the two columns of the one of the two functions.
#[verifier::prophetic]
pub(super) open spec fn reads_two(
    was: Lowering,
    is: Lowering,
    r: Term,
    column: Text,
    name: Text,
    args: Seq<(Option<&str>, &Part)>,
    ignores: bool,
    made: formal::Json,
    depth: nat,
) -> bool {
    if name == "window.range"@ {
        reads_range(was, is, r, column, args, ignores, made, depth)
    } else {
        reads_median(was, is, r, column, args, ignores, made, depth)
    }
}

/// The four names are four.
pub(super) proof fn lemma_read_names()
    ensures
        "window.range"@ != "window.median"@,
{
    letters!["window.range" "window.median"];
    assert("window.range"@.len() == 12 && "window.median"@.len() == 13);
}

/// The name under which the pick of the middle value is open.
pub proof fn lemma_median_pick(id: Text)
    requires
        id == "yaral"@ + seq![':'] + "median_pick"@,
    ensures
        id == "yaral:median_pick"@,
{
    letters!["yaral" "median_pick" "yaral:median_pick"];
    assert(id =~= "yaral:median_pick"@);
}

/// A number made of a value that is no list is none.
pub(super) proof fn lemma_number_plain(v: Value)
    requires
        !(v is List),
    ensures
        !(as_kind(v, Kind_::Real, None) is List),
{
}

/// `coalesce` of a value and one that is there is the first that is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_coalesce_two(
    w: World,
    r: Term,
    args: Seq<Term>,
    at: Scope,
    x: Value,
    y: Value,
)
    requires
        args.len() == 2,
        forall|t: means::Term| #[trigger]
            says_term(r.formal(), t) ==> (t matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("coalesce"@, each(args)), f)),
        r.formal() == call_json("coalesce"@, each(args)),
        worth(w, args[0], at, x),
        worth(w, args[1], at, y),
        !(y is Missing),
    ensures
        worth(
            w,
            r,
            at,
            if x is Missing {
                y
            } else {
                x
            },
        ),
{
    let v = if x is Missing {
        y
    } else {
        x
    };
    letters!["coalesce" "empty" "call" "args"];
    lemma_calls("coalesce"@, each(args));
    assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
        w,
        t,
        at,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each(args), t);
        reveal(form::function_form);
        reveal(form::coalesce_form);
        let f = t->Call_0;
        assert(f == means::Function::Coalesce { empty: means::Choice::Set(false) });
        let values = seq![x, y];
        lemma_arguments_give(w, args, t->Call_1, at, values);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Ok::<Value, Stop>(v) by {
            lemma_first_of_two(w.env, x, y, inner_of(w, f, here));
        }
        lemma_call_gives(w, f, t->Call_1, at, values, v);
    }
}

proof fn lemma_first_of_two(e: Env, x: Value, y: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        !(y is Missing),
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![x, y],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            if x is Missing {
                y
            } else {
                x
            },
        ),
{
    reveal(call);
    let of = seq![x, y];
    let keep = |v: Value|
        !(v is Missing) && !(taken(e, means::Choice::Set(false)) && v == Value::Str(Seq::empty()));
    reveal_with_fuel(Seq::filter, 3);
    assert(of.drop_last() =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<Value>::empty());
    assert(of.filter(keep) =~= if x is Missing {
        seq![y]
    } else {
        seq![x, y]
    });
}

/// `list` of two values is the two, a missing one left out.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_listed_two(
    w: World,
    r: Term,
    args: Seq<Term>,
    at: Scope,
    x: Value,
    y: Value,
)
    requires
        args.len() == 2,
        forall|t: means::Term| #[trigger]
            says_term(r.formal(), t) ==> (t matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("list"@, each(args)), f)),
        r.formal() == call_json("list"@, each(args)),
        worth(w, args[0], at, x),
        worth(w, args[1], at, y),
    ensures
        worth(w, r, at, Value::List(present(seq![x, y]))),
{
    let v = Value::List(present(seq![x, y]));
    letters!["list" "call" "args"];
    lemma_calls("list"@, each(args));
    assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
        w,
        t,
        at,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "list"@, each(args), t);
        reveal(form::function_form);
        let f = t->Call_0;
        assert(f == means::Function::List);
        let values = seq![x, y];
        lemma_arguments_give(w, args, t->Call_1, at, values);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Ok::<Value, Stop>(v) by {
            reveal(call);
        }
        lemma_call_gives(w, f, t->Call_1, at, values, v);
    }
}

/// What is read of one column, whose term is at its place.
pub(super) proof fn lemma_alone_read(
    field: Term,
    placed: Term,
    made: Term,
    column: Text,
    float: bool,
    ignores: bool,
)
    requires
        dressed(placed.formal(), field.formal()),
        plainly(field.formal()),
        plainly(placed.formal()),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
        forall|w: World, s: Scope, v: Value|
            #![trigger worth(w, placed, s, v)]
            worth(w, placed, s, v) && plainly(placed.formal()) && !(v is List) ==> worth(
                w,
                made,
                s,
                read_as(float, ignores, v),
            ),
    ensures
        forall|w: World, s: Scope, v: Value|
            #![trigger gives(w, means::Term::Field(column, None), s, v)]
            gives(w, means::Term::Field(column, None), s, v) && !(v is List) ==> worth(
                w,
                made,
                s,
                read_as(float, ignores, v),
            ),
{
    assert forall|w: World, s: Scope, v: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v)]
        gives(w, means::Term::Field(column, None), s, v) && !(v is List) implies worth(
        w,
        made,
        s,
        read_as(float, ignores, v),
    ) by {
        lemma_field_worth(w, field, s, column, v);
        lemma_placed_worth(w, placed, field, s, v);
    }
}

/// The list of what is read of a column and of another term is the range.
pub(super) proof fn lemma_range_read(
    field: Term,
    placed: Term,
    least: Term,
    greatest: Term,
    listed: Term,
    made: Term,
    column: Text,
    ignores: bool,
    other: Term,
)
    requires
        dressed(placed.formal(), field.formal()),
        plainly(field.formal()),
        plainly(placed.formal()),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
        forall|w: World, s: Scope, v: Value|
            #![trigger worth(w, placed, s, v)]
            worth(w, placed, s, v) && plainly(placed.formal()) && !(v is List) ==> worth(
                w,
                least,
                s,
                read_as(true, ignores, v),
            ),
        plainly(other.formal()),
        forall|w: World, s: Scope, u: Value|
            #![trigger worth(w, other, s, u)]
            worth(w, other, s, u) && plainly(other.formal()) && !(u is List) ==> worth(
                w,
                greatest,
                s,
                read_as(true, ignores, u),
            ),
        listed.formal() == call_json("list"@, each(seq![least, greatest])),
        forall|t: means::Term| #[trigger]
            says_term(listed.formal(), t) ==> (t matches means::Term::Call(f, xs, false)
                && terms_say(each(seq![least, greatest]), xs) && says_function(
                call_json("list"@, each(seq![least, greatest])),
                f,
            )),
        plainly(listed.formal()),
        dressed(made.formal(), listed.formal()),
    ensures
        is_range_of(made, column, ignores, other),
{
    assert forall|w: World, s: Scope, v: Value, u: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v), worth(w, other, s, u)]
        gives(w, means::Term::Field(column, None), s, v) && worth(w, other, s, u) && !(v is List)
            && !(u is List) implies worth(w, made, s, range_of(ignores, v, u)) by {
        lemma_field_worth(w, field, s, column, v);
        lemma_placed_worth(w, placed, field, s, v);
        let (a, b) = (read_as(true, ignores, v), read_as(true, ignores, u));
        assert(worth(w, least, s, a));
        assert(worth(w, greatest, s, b));
        lemma_listed_two(w, listed, seq![least, greatest], s, a, b);
        lemma_placed_worth(w, made, listed, s, range_of(ignores, v, u));
    }
}

/// What is read of the column or of another term, by what is picked, is the median.
pub(super) proof fn lemma_median_read(
    field: Term,
    low: Term,
    high: Term,
    open: Term,
    why: Unknown,
    shown: Term,
    made: Term,
    column: Text,
    ignores: bool,
)
    requires
        why.name() == "yaral"@ + seq![':'] + "median_pick"@,
        dressed(low.formal(), field.formal()),
        plainly(field.formal()),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
        forall|x: means::Term| #[trigger]
            says_term(open.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                low.formal(),
                high.formal(),
            )),
        plainly(open.formal()),
        dressed(shown.formal(), open.formal()),
        plainly(shown.formal()),
        forall|w: World, s: Scope, v: Value|
            #![trigger worth(w, shown, s, v)]
            worth(w, shown, s, v) && plainly(shown.formal()) && !(v is List) ==> worth(
                w,
                made,
                s,
                read_as(true, ignores, v),
            ),
    ensures
        is_median_of(made, column, ignores, high),
{
    lemma_median_pick(why.name());
    assert forall|w: World, s: Scope, v: Value, u: Value|
        #![trigger gives(w, means::Term::Field(column, None), s, v), worth(w, high, s, u)]
        gives(w, means::Term::Field(column, None), s, v) && worth(w, high, s, u) && !(v is List)
            && !(u is List) implies worth(w, made, s, median_of(w.env, ignores, v, u)) by {
        let one = if second(w.env, "yaral:median_pick"@) {
            u
        } else {
            v
        };
        lemma_field_worth(w, field, s, column, v);
        lemma_placed_worth(w, low, field, s, v);
        lemma_either(w, open, why, low, high, s, one);
        lemma_placed_worth(w, shown, open, s, one);
        assert(worth(w, made, s, read_as(true, ignores, one)));
    }
}

/// The inputs of any of some sets.
pub(super) open spec fn read_by(sets: Seq<BTreeSet<usize>>) -> Set<usize>
    decreases sets.len(),
{
    if sets.len() == 0 {
        Set::empty()
    } else {
        read_by(sets.drop_last()).union(sets.last()@)
    }
}

/// Whether the sets are sets as `std` keeps them.
pub(super) open spec fn kept_sets(l: Lowering, sets: Seq<BTreeSet<usize>>) -> bool {
    btree_set_inv(&l.optional) && forall|k: int|
        0 <= k < sets.len() ==> btree_set_inv(#[trigger] &sets[k])
}

/// Whether an input is a data table.
pub(super) open spec fn is_table_input(l: Lowering, i: usize) -> bool {
    i < l.inputs@.len() && l.inputs@[i as int].source is Table
}

/// Whether each of some inputs is a data table.
pub(super) open spec fn all_tables(l: Lowering, of: Set<usize>) -> bool {
    forall|i: usize| #[trigger] of.contains(i) ==> is_table_input(l, i)
}

/// Whether a row has an event of one of some inputs, where each of them may be absent.
pub(super) open spec fn has_one_of(l: Lowering, row: Record, of: Set<usize>) -> bool {
    may_miss(l, of) ==> has_some(l, row, of)
}

/// Whether a value counts as there: an empty list is none.
pub(super) open spec fn there_is(v: Value) -> bool {
    there(v)
}

/// Whether a term as JSON writes it has a value.
pub(super) open spec fn worth_json(w: World, j: formal::Json, at: Scope, v: Value) -> bool {
    forall|x: means::Term| #[trigger] says_term(j, x) ==> gives(w, x, at, v)
}

/// Whether a predicate is one of two that is open under a name.
pub(super) open spec fn is_open_of(
    r: Predicate,
    why: Unknown,
    one: Predicate,
    other: Predicate,
) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
            of,
            why,
            one.formal(),
            other.formal(),
        ))
}

/// The side that leaves rows out: the rows with one of the events, and beside it, where the
/// aggregate has an argument, the rows where that argument has a value although each field it
/// reads of an event is missing.
#[verifier::prophetic]
pub(super) open spec fn left_sides(
    l: Lowering,
    other: Predicate,
    total: formal::Json,
    read: Set<usize>,
) -> bool {
    match get(total, "of"@) {
        None => forall|w: World, s: Scope| #[trigger]
            true_when(w, other, s, has_one_of(l, s.row, read)),
        Some(j) => exists|of: Json, nulled: Json|
            #![trigger call_ensures(without_fields, (&of,), nulled)]
            json(of) == j && call_ensures(without_fields, (&of,), nulled) && forall|
                w: World,
                s: Scope,
                v: Value,
            | #[trigger]
                worth_json(w, json(nulled), s, v) ==> true_when(
                    w,
                    other,
                    s,
                    has_one_of(l, s.row, read) || there_is(v),
                ),
    }
}

/// What is left out of an aggregate, by the inputs that its argument reads: open
/// (`absent_values`) between every row and [`left_sides`].
#[verifier::prophetic]
pub(super) open spec fn is_left_out(
    l: Lowering,
    r: Predicate,
    total: formal::Json,
    read: Set<usize>,
) -> bool {
    exists|why: Unknown, always: Predicate, other: Predicate|
        #![trigger is_open_of(r, why, always, other)]
        {
            &&& is_open_of(r, why, always, other)
            &&& why.name() == l.profile.says().language + seq![':'] + "absent_values"@
            &&& forall|w: World, s: Scope| #[trigger] true_when(w, always, s, true)
            &&& left_sides(l, other, total, read)
        }
}

/// The same of the needs of an argument, where they are sets of events with an id.
#[verifier::prophetic]
pub(super) open spec fn for_sets(
    l: Lowering,
    r: Predicate,
    total: formal::Json,
    sets: Seq<BTreeSet<usize>>,
) -> bool {
    kept_sets(l, sets) && owned(l, read_by(sets)) && !all_tables(l, read_by(sets)) ==> is_left_out(
        l,
        r,
        total,
        read_by(sets),
    )
}

/// The same of some needs.
#[verifier::prophetic]
pub(super) open spec fn says_left_out(l: Lowering, r: Predicate, total: formal::Json) -> bool {
    exists|sets: Seq<BTreeSet<usize>>| #[trigger] for_sets(l, r, total, sets)
}

/// One element more of a list, as a set.
pub(super) proof fn lemma_one_taken(of: Seq<usize>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        of.take(i + 1).to_set() == of.take(i).to_set().insert(of[i]),
{
    assert(of.take(i + 1) =~= of.take(i).push(of[i]));
    of.take(i).lemma_push_to_set_commute(of[i]);
}

/// One set more.
pub(super) proof fn lemma_read_more(sets: Seq<BTreeSet<usize>>, k: int, inputs: Seq<usize>)
    requires
        0 <= k < sets.len(),
        forall|i: usize| #[trigger] sets[k]@.contains(i) <==> inputs.contains(i),
    ensures
        read_by(sets.take(k + 1)) == read_by(sets.take(k)).union(inputs.to_set()),
{
    assert(sets.take(k + 1).drop_last() =~= sets.take(k));
    assert(sets[k]@ =~= inputs.to_set());
}

/// The sets of one input each are had where each input that may be absent is there.
pub(super) proof fn lemma_each_shared(
    l: Lowering,
    name: Text,
    all: Set<usize>,
    inputs: Seq<usize>,
    sets: Seq<BTreeSet<usize>>,
)
    requires
        shared_have_ids(l, name),
        all == shared(l, name),
        forall|i: usize| #[trigger] all.contains(i) <==> inputs.contains(i),
        sets.len() == inputs.len(),
        forall|k: int|
            0 <= k < sets.len() ==> btree_set_inv(#[trigger] &sets[k]) && sets[k]@
                == Set::empty().insert(inputs[k]),
    ensures
        have_ids(l, sets),
        forall|row: Record| #[trigger] all_have(l, row, sets) == shared_there(l, row, name),
{
    assert forall|k: int| 0 <= k < sets.len() implies btree_set_inv(#[trigger] &sets[k])
        && is_owned(l, sets[k]@) by {
        assert(inputs.contains(inputs[k]));
        assert(all.contains(inputs[k]));
    }
    assert forall|row: Record| #[trigger] all_have(l, row, sets) == shared_there(l, row, name) by {
        if all_have(l, row, sets) {
            assert forall|i: usize| #[trigger]
                shared(l, name).contains(i) && l.optional@.contains(i) implies has_event(
                l,
                row,
                i as int,
            ) by {
                assert(inputs.contains(i));
                let k = choose|k: int| 0 <= k < inputs.len() && inputs[k] == i;
                assert(sets[k]@.contains(i));
                assert(may_miss(l, sets[k]@));
                assert(has_some(l, row, sets[k]@));
            }
        }
        if shared_there(l, row, name) {
            assert forall|k: int|
                0 <= k < sets.len() && may_miss(l, (#[trigger] sets[k])@) implies has_some(
                l,
                row,
                sets[k]@,
            ) by {
                assert(btree_set_inv(&sets[k]));
                let i = inputs[k];
                assert(inputs.contains(i));
                assert(sets[k]@.contains(i));
                assert(shared(l, name).contains(i));
                assert(l.optional@.contains(i));
                assert(has_event(l, row, i as int));
            }
        }
    }
}

/// One set of events with an id.
pub(super) proof fn lemma_one_set(l: Lowering, sets: Seq<BTreeSet<usize>>)
    requires
        btree_set_inv(&l.optional),
        sets.len() == 1,
        btree_set_inv(&sets[0]),
        owned(l, sets[0]@),
    ensures
        have_ids(l, sets),
        forall|row: Record| #[trigger] all_have(l, row, sets) == has_one_of(l, row, sets[0]@),
{
    assert forall|row: Record| #[trigger]
        all_have(l, row, sets) == has_one_of(l, row, sets[0]@) by {
        if all_have(l, row, sets) {
            assert(may_miss(l, sets[0]@) ==> has_some(l, row, sets[0]@));
        }
    }
}

/// `true` at a place is always met.
pub(super) proof fn lemma_always(w: World, r: Predicate, of: Predicate, at: Scope)
    requires
        dressed(r.formal(), of.formal()),
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
    ensures
        true_when(w, r, at, true),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        true,
    ) by {
        lemma_dressed(r.formal(), of.formal(), p);
        lemma_literal_tells(w, Truth::True, at);
    }
}

/// An open predicate of two drafts is one.
pub(super) proof fn lemma_is_open(r: Predicate, why: Unknown, one: Predicate, other: Predicate)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                one.formal(),
                other.formal(),
            )),
    ensures
        is_open_of(r, why, one, other),
{
}

/// Either of the rows that are there, or those where a value is.
pub(super) proof fn lemma_there_or_value(
    w: World,
    r: Predicate,
    either: Predicate,
    test: Predicate,
    placed: Predicate,
    has: Predicate,
    value: Term,
    at: Scope,
    v: Value,
    held: bool,
    sets: Seq<BTreeSet<usize>>,
    l: Lowering,
)
    requires
        dressed(r.formal(), either.formal()),
        dressed(placed.formal(), has.formal()),
        forall|p: means::Predicate| #[trigger]
            says(either.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![test, placed],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(has.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                value.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        true_when(w, test, at, held),
        worth_json(w, value.formal(), at, v),
    ensures
        true_when(w, r, at, held || there_is(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        held || there_is(v),
    ) by {
        lemma_dressed(r.formal(), either.formal(), p);
        let ps = p->Any_0;
        assert(says(seq![test, placed][0].formal(), ps[0]));
        assert(says(seq![test, placed][1].formal(), ps[1]));
        lemma_dressed(placed.formal(), has.formal(), ps[1]);
        let x = ps[1]->Present_0;
        lemma_present_tells(w, x, at, v);
        let hold = seq![held, there_is(v)];
        lemma_any_tells(w, ps, at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (held || there_is(v))) by {
            assert(hold[0] == held && hold[1] == there_is(v));
        }
    }
}

/// The functions whose aggregate is proved here. Not `stddev`, of which it is open what it is
/// over, not `window.first` and `window.last`, which read in an order ([`super::ended`]) and
/// have two arguments, not `window.median` and `window.range`, which are made of two aggregates,
/// and not `earliest` and `latest`, whose column is read at the resolution of a microsecond.
pub open spec fn is_proved(name: Text) -> bool {
    name == "count"@ || name == "count_distinct"@ || name == "sum"@ || name == "avg"@ || name
        == "window.avg"@ || name == "min"@ || name == "max"@ || name == "array"@ || name
        == "array_distinct"@ || name == "window.variance"@ || name == "window.stddev"@
}

/// The word and the options of the aggregate that the lowering makes of a function.
pub open spec fn said_by(name: Text) -> (Seq<char>, Seq<(Seq<char>, formal::Json)>) {
    if name == "window.variance"@ {
        ("variance"@, seq![("over"@, Over::Sample.formal()), ("one"@, OfOne::Missing.formal())])
    } else if name == "window.stddev"@ {
        ("stdev"@, seq![("over"@, Over::Sample.formal()), ("one"@, OfOne::Missing.formal())])
    } else {
        (
            if name == "count"@ {
                "count"@
            } else if name == "count_distinct"@ {
                "distinct"@
            } else if name == "sum"@ {
                "sum"@
            } else if name == "avg"@ || name == "window.avg"@ {
                "avg"@
            } else if name == "min"@ || name == "earliest"@ {
                "min"@
            } else if name == "max"@ || name == "latest"@ {
                "max"@
            } else if name == "array"@ {
                "list"@
            } else {
                "set"@
            },
            Seq::empty(),
        )
    }
}

/// How many elements an array keeps, as a number of the module.
pub open spec fn cap_word(search: bool) -> u32 {
    if search {
        1_000
    } else {
        25
    }
}

/// What the lowering writes of a function: the aggregate `base`, perhaps with its place and
/// with rows left out, the most elements of an array and what one value of a spread gives.
pub open spec fn is_total_json(
    j: formal::Json,
    base: formal::Json,
    name: Text,
    search: bool,
) -> bool {
    &&& j is Object
    &&& forall|k: Seq<char>|
        k != "at"@ && k != "via"@ && k != "written"@ && k != "where"@ && k != "max"@ && k != "over"@
            && k != "one"@ ==> #[trigger] get(j, k) == get(base, k)
    &&& get(j, "max"@) == if name == "array"@ || name == "array_distinct"@ {
        Some(by_whom(cap_word(search).formal(), From::Engine))
    } else {
        get(base, "max"@)
    }
    &&& name != "stddev"@ ==> get(j, "over"@) == get(base, "over"@)
}

/// The names under which an aggregate says something are different.
pub proof fn lemma_option_names()
    ensures
        "over"@ != "max"@ && "one"@ != "max"@ && "over"@ != "one"@ && "where"@ != "max"@ && "where"@
            != "over"@ && "where"@ != "one"@ && "where"@ != "at"@ && "where"@ != "via"@ && "where"@
            != "written"@ && "max"@ != "at"@ && "max"@ != "via"@ && "max"@ != "written"@ && "over"@
            != "at"@ && "over"@ != "via"@ && "over"@ != "written"@,
{
    letters!["over" "one" "max" "where" "at" "via" "written"];
    assert("over"@.len() == 4 && "where"@.len() == 5 && "written"@.len() == 7);
    assert("max"@.len() == 3 && "one"@.len() == 3 && "via"@.len() == 3 && "at"@.len() == 2);
    assert("max"@[0] == 'm' && "one"@[0] == 'o' && "via"@[0] == 'v');
}

/// Whether the value of each of these arguments is proved.
pub(super) open spec fn all_covered(args: Seq<(Option<&str>, &Part)>, depth: nat) -> bool {
    forall|i: int| 0 <= i < args.len() ==> covered(*(#[trigger] args[i]).1, depth)
}

/// Whether this is what the lowering writes of a function under a column, of this term, with
/// no row left out.
pub(super) open spec fn is_total_with(
    made: Aggregate,
    name: Text,
    column: Text,
    search: bool,
    agg: Agg,
    of: Term,
) -> bool {
    &&& agg.reads() == Some(of)
    &&& agg.says() == said_by(name)
    &&& is_total_json(made.formal(), aggregate_json(column, agg), name, search)
    &&& get(made.formal(), "where"@) is None
}

/// Whether this is what the lowering writes of a function under a column, of a term that has
/// the value of an argument on every joined row that fits its row of the meaning.
pub(super) open spec fn is_total_of(
    was: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
) -> bool {
    exists|agg: Agg, t: Term| #[trigger]
        is_total_with(made, name, column, is.search, agg, t) && gives_value(
            was,
            is,
            t,
            of,
            Level::Above,
            depth,
        )
}

/// Whether a call is one of the functions proved here, of one argument whose value is proved.
pub(super) open spec fn reads_one(call: Call, depth: nat) -> bool {
    &&& is_proved(call.name@)
    &&& call.args@.len() == 1
    &&& call.args@[0].name is None
    &&& call.args@[0].value matches Some(of) && covered(of, depth)
}

/// Whether the profile has a function, as it has each that is proved here.
pub(super) open spec fn has_function(l: Lowering, name: Text) -> bool {
    l.profile.says().rows.contains_key(("function"@, name))
}

/// Whether an aggregate reads every row: where the condition lets no event be absent.
pub(super) open spec fn leaves_none(l: Lowering) -> bool {
    l.optional@.len() == 0
}

/// The same as [`is_total_of`], but where it is not `whole` perhaps with rows left out.
pub(super) open spec fn is_total_but(
    was: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
    whole: bool,
) -> bool {
    exists|agg: Agg, t: Term| #[trigger]
        is_said_of(made, name, column, is.search, agg, t) && gives_value(
            was,
            is,
            t,
            of,
            Level::Above,
            depth,
        ) && (whole ==> get(made.formal(), "where"@) is None)
}

/// Whether this is what the lowering writes of a function under a column, of this term, with
/// any condition.
pub(super) open spec fn is_said_of(
    made: Aggregate,
    name: Text,
    column: Text,
    search: bool,
    agg: Agg,
    of: Term,
) -> bool {
    &&& agg.reads() == Some(of)
    &&& agg.says() == said_by(name)
    &&& is_total_json(made.formal(), aggregate_json(column, agg), name, search)
}

/// Whether this is a count of the different values of a term under a column, which reads every
/// row where it is `whole`.
pub(super) open spec fn is_count_of(
    made: Aggregate,
    column: Text,
    search: bool,
    x: means::Term,
    whole: bool,
) -> bool {
    &&& exists|agg: Agg, t: Term| #[trigger]
        is_said_of(made, "count_distinct"@, column, search, agg, t) && reads(t, x)
    &&& whole ==> get(made.formal(), "where"@) is None
}

/// The same of the value that the pages have for the argument, which they read as a part of its
/// own: at whatever depth the lowering reads it, as long as all of it is above the limit.
pub(super) proof fn lemma_total_asked(
    was: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
    a: means::Aggregate,
)
    requires
        proved_in(was),
        is_proved(name),
        is_total_but(was, is, made, name, column, of, depth, true),
        says_aggregate(made.formal(), a),
        shallow(of, depth),
    ensures
        a.name == column && a.condition is None && !a.each,
        a.order is None && a.estimate is None,
        forall|e: Env| #[trigger] is_agg_of(e, is.search, name, a),
        a.of matches Some(x) && forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, Level::Above, q, w, s), value(q, of, 0)]
            fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, depth) ==> gives(
                w,
                x,
                s,
                value(q, of, 0),
            ),
{
    lemma_total_whole(was, is, made, name, column, of, depth);
    lemma_total_reads(was, is, made, name, column, of, depth, a);
    lemma_shallower(of, 0, depth);
    let x = a.of->Some_0;
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, Level::Above, q, w, s), value(q, of, 0)]
        fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, depth) implies gives(
        w,
        x,
        s,
        value(q, of, 0),
    ) by {
        lemma_alike_at(q, of, 0, depth);
        assert(meant(q, of, 0, None) == meant(q, of, depth, None));
    }
}

/// What the module has for a count of the different values of a term.
pub(super) proof fn lemma_count_reads(
    made: Aggregate,
    column: Text,
    search: bool,
    x: means::Term,
    a: means::Aggregate,
)
    requires
        is_count_of(made, column, search, x, true),
        says_aggregate(made.formal(), a),
    ensures
        a.name == column && a.condition is None,
        !a.each && a.order is None && a.estimate is None,
        a.agg is Distinct,
        a.of == Some(x),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_said_of(made, "count_distinct"@, column, search, agg, t) && reads(t, x);
    lemma_total_read(made.formal(), column, agg, t, "count_distinct"@, search, a);
    let e = arbitrary::<Env>();
    assert(is_agg_of(e, search, "count_distinct"@, a));
    lemma_names();
}

/// An aggregate that leaves out no row is the function's.
pub(super) proof fn lemma_total_whole(
    was: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
)
    requires
        is_total_but(was, is, made, name, column, of, depth, true),
    ensures
        is_total_of(was, is, made, name, column, of, depth),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_said_of(made, name, column, is.search, agg, t) && gives_value(
            was,
            is,
            t,
            of,
            Level::Above,
            depth,
        ) && get(made.formal(), "where"@) is None;
    assert(is_total_with(made, name, column, is.search, agg, t));
}

/// A term has the value of a part also where the lowering has grown since.
proof fn lemma_value_later(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    t: Term,
    of: Part,
    depth: nat,
)
    requires
        gives_value(was, mid, t, of, Level::Above, depth),
        grows(mid, is),
    ensures
        gives_value(was, is, t, of, Level::Above, depth),
{
    if proved_in(was) {
        lemma_grows_on(was, mid, is);
        assert forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, Level::Above, q, w, s), meant(q, of, depth, None)]
            fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, depth) implies worth(
            w,
            t,
            s,
            meant(q, of, depth, None),
        ) by {
            lemma_fits_fewer(mid, is, Level::Above, q, w, s);
        }
    }
}

/// A function's aggregate, whose rows a condition may leave out.
pub(super) proof fn lemma_total_but(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    first: Aggregate,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
)
    requires
        is_total_of(was, mid, first, name, column, of, depth),
        grows(mid, is),
        made == first || exists|p: formal::Json| #[trigger]
            put_in(first.formal(), "where"@, p, made.formal()) && !reads_every(was, of),
    ensures
        is_total_but(was, is, made, name, column, of, depth, reads_every(was, of)),
{
    lemma_option_names();
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_total_with(first, name, column, mid.search, agg, t) && gives_value(
            was,
            mid,
            t,
            of,
            Level::Above,
            depth,
        );
    lemma_value_later(was, mid, is, t, of, depth);
    assert(is_said_of(made, name, column, is.search, agg, t));
}

/// An aggregate is what it was where the lowering has grown since.
pub(super) proof fn lemma_total_later(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
    whole: bool,
)
    requires
        is_total_but(was, mid, made, name, column, of, depth, whole),
        grows(mid, is),
    ensures
        is_total_but(was, is, made, name, column, of, depth, whole),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_said_of(made, name, column, mid.search, agg, t) && gives_value(
            was,
            mid,
            t,
            of,
            Level::Above,
            depth,
        ) && (whole ==> get(made.formal(), "where"@) is None);
    lemma_value_later(was, mid, is, t, of, depth);
    assert(is_said_of(made, name, column, is.search, agg, t));
}

/// Under another name an aggregate is that of the same function, under that column.
pub(super) proof fn lemma_total_named(
    was: Lowering,
    start: Lowering,
    mid: Lowering,
    is: Lowering,
    first: Aggregate,
    made: Aggregate,
    name: Text,
    column: Text,
    new: Text,
    of: Part,
    whole: bool,
)
    requires
        is_total_but(start, mid, first, name, column, of, 1, whole),
        put_in(first.formal(), "name"@, formal::Json::Str(new), made.formal()),
        grows(was, start) && grows(start, was),
        grows(mid, is),
    ensures
        is_total_but(was, is, made, name, new, of, 1, whole),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_said_of(first, name, column, mid.search, agg, t) && gives_value(
            start,
            mid,
            t,
            of,
            Level::Above,
            1,
        ) && (whole ==> get(first.formal(), "where"@) is None);
    lemma_value_later(start, mid, is, t, of, 1);
    assert(gives_value(was, is, t, of, Level::Above, 1)) by {
        if proved_in(was) {
            lemma_grows_on(was, start, is);
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(is, Level::Above, q, w, s), meant(q, of, 1, None)]
                fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, 1) implies worth(
                w,
                t,
                s,
                meant(q, of, 1, None),
            ) by {
                lemma_same_ready(was, start, Level::Above, q, of, 1);
            }
        }
    }
    lemma_names();
    lemma_option_names();
    letters!["name" "agg" "of" "where" "max" "over" "one" "at" "via" "written"];
    let a = aggregate_json(column, agg)->Object_0;
    let b = aggregate_json(new, agg)->Object_0;
    lemma_there(b, 0);
    assert(b[0] == ("name"@, formal::Json::Str(new)));
    assert forall|k: Seq<char>| k != "name"@ implies #[trigger] get(aggregate_json(new, agg), k)
        == get(aggregate_json(column, agg), k) by {
        lemma_other_names(a, b, k);
    }
    assert(is_said_of(made, name, new, is.search, agg, t));
}

/// Members that differ in the first alone say the same under every other name.
proof fn lemma_other_names(
    a: Seq<(Seq<char>, formal::Json)>,
    b: Seq<(Seq<char>, formal::Json)>,
    k: Seq<char>,
)
    requires
        a.len() == b.len(),
        a.len() > 0,
        a[0].0 == b[0].0 && a[0].0 != k,
        forall|i: int| 1 <= i < a.len() ==> a[i] == b[i],
    ensures
        get(formal::Json::Object(a), k) == get(formal::Json::Object(b), k),
    decreases a.len(),
{
    reveal_with_fuel(member, 2);
    if a.len() > 1 {
        assert(a.last() == b.last());
        lemma_other_names(a.drop_last(), b.drop_last(), k);
    } else {
        assert(a.drop_last().len() == 0 && b.drop_last().len() == 0);
    }
}

/// What an aggregate says without a condition has none.
pub(super) proof fn lemma_no_condition(column: Text, agg: Agg, name: Text)
    requires
        is_proved(name),
        agg.reads() is Some,
        agg.says() == said_by(name),
    ensures
        get(aggregate_json(column, agg), "where"@) is None,
{
    lemma_names();
    letters!["name" "agg" "of" "where" "over" "one"];
    lemma_option_names();
    lemma_absent(aggregate_json(column, agg)->Object_0);
}

/// What the module has for a function that the lowering makes of its first argument: the
/// function's aggregate, under the column, of a term that has the argument's value on every
/// joined row that fits its row of the meaning.
pub(super) proof fn lemma_total_reads(
    was: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    depth: nat,
    a: means::Aggregate,
)
    requires
        proved_in(was),
        is_proved(name),
        is_total_of(was, is, made, name, column, of, depth),
        says_aggregate(made.formal(), a),
    ensures
        a.name == column && a.condition is None && !a.each,
        a.order is None && a.estimate is None,
        forall|e: Env| #[trigger] is_agg_of(e, is.search, name, a),
        a.of matches Some(x) && forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, Level::Above, q, w, s), meant(q, of, depth, None)]
            fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, depth) ==> gives(
                w,
                x,
                s,
                meant(q, of, depth, None),
            ),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_total_with(made, name, column, is.search, agg, t) && gives_value(
            was,
            is,
            t,
            of,
            Level::Above,
            depth,
        );
    lemma_total_read(made.formal(), column, agg, t, name, is.search, a);
    let x = a.of->Some_0;
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, Level::Above, q, w, s), meant(q, of, depth, None)]
        fits(is, Level::Above, q, w, s) && ready(was, Level::Above, q, of, depth) implies gives(
        w,
        x,
        s,
        meant(q, of, depth, None),
    ) by {
        assert(worth(w, t, s, meant(q, of, depth, None)));
    }
}

/// What is read of what the lowering writes: the aggregate of the module, of the term it was
/// given, that reads each row once and as it is, but for those that its condition leaves out.
#[verifier::spinoff_prover]
pub proof fn lemma_total_read(
    j: formal::Json,
    under: Text,
    agg: Agg,
    of: Term,
    name: Text,
    search: bool,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        is_total_json(j, aggregate_json(under, agg), name, search),
        is_proved(name),
        agg.reads() == Some(of),
        agg.says() == said_by(name),
    ensures
        a.name == under,
        !a.each && a.order is None && a.estimate is None,
        a.of matches Some(x) && says_term(of.formal(), x),
        match (get(j, "where"@), a.condition) {
            (Some(v), Some(p)) => says(v, p),
            (None, None) => true,
            _ => false,
        },
        forall|e: Env| #[trigger] is_agg_of(e, search, name, a),
{
    lemma_names();
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "empty" "skip_missing" "over" "one" "at" "via" "written"];
    letters!["count" "distinct" "sum" "avg" "min" "max" "stdev" "variance" "percentile" "first" "last" "any" "list" "set"];
    let base = aggregate_json(under, agg);
    let all = base->Object_0;
    let head = seq![
        ("name"@, formal::Json::Str(under)),
        ("agg"@, formal::Json::Str(agg.says().0)),
        ("of"@, of.formal()),
    ];
    assert(all =~= head + agg.says().1);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(all[0] == head[0] && all[1] == head[1] && all[2] == head[2]);
    if name == "window.variance"@ || name == "window.stddev"@ {
        assert(all[3] == ("over"@, Over::Sample.formal()));
        assert(all[4] == ("one"@, OfOne::Missing.formal()));
        lemma_there(all, 3);
    }
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "empty"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "empty"@) == get(base, "empty"@));
    reveal(form::agg);
    if name == "array"@ || name == "array_distinct"@ {
        lemma_count(cap_word(search), a.max->0);
        assert(a.max == Some(means::Choice::Set(cap(search))));
        assert forall|e: Env| #[trigger] is_agg_of(e, search, name, a) by {
            assert(taken_if(e, a.max) == Some(cap(search)));
        }
    } else if name == "window.variance"@ {
        if let means::Agg::Variance(over, _) = a.agg {
            lemma_set(Over::Sample, over);
            assert forall|e: Env| #[trigger] is_agg_of(e, search, name, a) by {
                assert(taken(e, over) == Over::Sample);
            }
        }
    } else if name == "window.stddev"@ {
        if let means::Agg::Stdev(over, _) = a.agg {
            lemma_set(Over::Sample, over);
            assert forall|e: Env| #[trigger] is_agg_of(e, search, name, a) by {
                assert(taken(e, over) == Over::Sample);
            }
        }
    }
}

/// The values that an aggregate reads of some rows.
pub open spec fn read_of(rows: Table, members: Seq<int>, value: spec_fn(Record) -> Value) -> Seq<
    Value,
> {
    members.map_values(|i: int| value(rows[i].row))
}

/// Whether the second argument of a function says to leave zeros out.
pub open spec fn leaves_zeros(call: Call) -> bool {
    argument(call, 1) matches Some(flag) && flag.is == Kind::Bool(true)
}

/// The values that an aggregate has to read of the rows of a group: those of its first
/// argument, but the zeros of a `window.avg` that leaves them out.
pub open spec fn asked_values(ctx: Ctx, members: Seq<Member>, call: Call) -> Seq<Value> {
    zeros_left_out(
        column(ctx, members, argument(call, 0)),
        call.name@ == "window.avg"@ && leaves_zeros(call),
    )
}

/// An aggregate that reads of its rows, each once and in any order, the values that the pages
/// say that the function has there gives what the pages say of them.
#[verifier::spinoff_prover]
pub proof fn lemma_gives_total(
    ctx: Ctx,
    members: Seq<Member>,
    call: Call,
    a: means::Aggregate,
    rows: Table,
    read: Seq<int>,
    value: spec_fn(Record) -> Value,
    v: Value,
)
    requires
        is_agg_of(ctx.base.env, ctx.base.search, call.name@, a),
        is_said(ctx.base.env, a, rows, read, Some(value), v),
        asked_values(ctx, members, call) == read_of(rows, read, value),
        are_single(asked_values(ctx, members, call)),
        is_same(call.name@, asked_values(ctx, members, call)),
    ensures
        is_total(ctx, members, call, v),
{
    let (e, search, name) = (ctx.base.env, ctx.base.search, call.name@);
    let xs = asked_values(ctx, members, call);
    lemma_names();
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, read.len()) && {
            let every = order.map_values(|i: int| one(value(rows[read[i]].row)));
            v == aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(value(rows[read[i]].row)));
    assert(every =~= order.map_values(|i: int| one(xs[i]))) by {
        assert forall|i: int| 0 <= i < order.len() implies #[trigger] every[i] == one(
            xs[order[i]],
        ) by {
            assert(0 <= order[i] < read.len());
        }
    }
    lemma_total(e, search, name, a, xs, order);
}

} // verus!
