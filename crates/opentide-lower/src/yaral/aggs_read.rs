//! What the aggregates that `outcome` writes are read as, and what they give of the rows of a
//! group: what the pages say that the function gives of the rows (`is_total`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::aggregated;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, is_order, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes;
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Duration, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_amount;
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, constant_says, each, says_function, term_opens, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_known, lemma_moved_gives, moves, second, value_in};
#[cfg(verus_keep_ghost)]
use crate::told::alike;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, fits as in_range};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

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
use crate::made::nodes::{
    aggregate_json, by_whom, lemma_aggregate_says, lemma_count, lemma_set, says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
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
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(w, x, at, v) by {}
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

/// What the module's `bin` of that width and origin gives.
#[verifier::spinoff_prover]
proof fn lemma_binned(w: World, f: means::Function, x: means::Term, o: means::Term, at: Scope, v: Value)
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
        assert(inner(0, Value::Missing) == Ok::<Value, Stop>(Value::Time(0)));
        assert(inner(0, v) == Ok::<Value, Stop>(Value::Time(0)));
        reveal(call);
        reveal(function);
        assert(seq![v].map_values(|v: Value| one(v)) =~= seq![v]);
        assert(seq![v][0] == v);
        assert(some_missing(seq![v]) <==> v is Missing);
        if v is Time {
            let n = v->Time_0;
            assert(n / 1_000 * 1_000 <= n && n - 1_000 < n / 1_000 * 1_000) by (nonlinear_arith);
        }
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
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, v) by {
        let open = x->Open_0;
        lemma_open_term_taken(w, open, at, v);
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
