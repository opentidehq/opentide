//! The windows of `match` on the rows of one variable: the column of the block that a row is
//! in, or a row for each hop window that holds it.
//!
//! What is proved: what the plans of [`tumbled`] and [`hopped`] are read as, and the rows that
//! they give ([`lemma_tumbled_rows`], [`lemma_hopped_rows`]): one for each window that
//! `windows_at` has for the time of the row, with the window's start in `$ws`, and for a hop its
//! end in `$we`. That those are the windows of the meaning is [`super::spans`]'s.
#[cfg(verus_keep_ghost)]
use std::boxed::Box;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Run, Scope, Stop, Table, Tuple, each_row, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{hop_is, reading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Reads;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{bin, down};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, over, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{DropKeep, Word as _};
use vstd::prelude::*;

use super::carried::column_term;
#[cfg(verus_keep_ghost)]
use super::carried::lemma_field_gives;
#[cfg(verus_keep_ghost)]
use super::chosen::spread;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::dates::lemma_alone;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{day, nanos};
#[cfg(verus_keep_ghost)]
use super::own_rows::lemma_all_stay;
#[cfg(verus_keep_ghost)]
use super::sifted::{
    lemma_turn, lemma_turned_rows, pairs_with, sets_turned, turned, turned_told, unread,
};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_gives, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Limit, Plan, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_amount, lemma_hop_says, lemma_lasting};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, constant_says, dressed, each, lemma_any_term, lemma_dressed_plan,
    lemma_dressed_term, lemma_read_term, open_json, pair, put_in, says_plan, says_term, terms_say,
};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_all_rows_given;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_constant_is, lemma_plain_gives, worth};

/// The instant that the examples of the pages have where nothing is said: 1970.
// unproved(no-promise): an example that a module shows, which no value depends on
#[verus_verify]
fn example() -> crate::form::Json {
    crate::form::object(vec![
        ("type", crate::form::text("time")),
        ("value", crate::form::text("1970-01-01T00:00:00Z")),
    ])
}

/// An open time of which the pages show one example.
#[verus_spec(r =>
    ensures
        any_of(r, why.name()),
)]
pub(super) fn epoch(why: &Unknown, at: ByteSpan) -> Term {
    let bare = Term::any(why);
    proof_decl! { let ghost first = bare.formal(); }
    let shown = bare.with("example", example());
    proof_decl! { let ghost second = shown.formal(); }
    let r = shown.at(at, &[]);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies is_any(
            x,
            why.name(),
        ) by {
            lemma_dressed_term(r.formal(), second, x);
            lemma_shown(*why, first, get(second, "example"@)->0, second);
            let deep = lemma_read_term(second, x);
            letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
                "box" "open" "id" "reason" "example"];
            reveal(form::term_form);
        }
    }
    r
}

/// The column of the block that the time in a column is in. The page's blocks of an hour and of
/// ten minutes start on the hour, as the epoch's grid does for a size that divides a day; where
/// others start is open.
#[verus_spec(r =>
    ensures
        tumbles(r.formal(), plan.formal(), time@, seconds as int, why.name()),
)]
pub(super) fn tumbled(plan: Plan, time: &str, seconds: i64, why: &Unknown, at: ByteSpan) -> Plan {
    let origin = if seconds > 0 && 86_400 % seconds == 0 {
        let bare = Term::constant(Constant::Time(0));
        proof_decl! { let ghost first = bare.formal(); }
        let zero = bare.at(at, &[]);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(zero.formal(), x) implies x
                == means::Term::Const(Value::Time(0)) by {
                lemma_dressed_term(zero.formal(), first, x);
                lemma_constant_is(Constant::Time(0), x->Const_0);
            }
        }
        zero
    } else {
        epoch(why, at)
    };
    let width = Limit::stated(Duration::seconds(seconds));
    let column = column_term(time, at);
    proof_decl! {
        let ghost (given, long, from) = (column, width.formal(), origin);
    }
    let args = vec![column];
    proof! { assert(args@ =~= seq![given]); }
    let first = Term::call("bin", args);
    proof_decl! { let ghost one = first.formal(); }
    let second = first.with("width", width);
    proof_decl! { let ghost two = second.formal(); }
    let third = second.with("origin", origin);
    proof_decl! { let ghost three = third.formal(); }
    let bin = third.at(at, &[]);
    proof! {
        assert forall|x: means::Term| 0 < seconds && nanos(seconds as int) <= i64::MAX
            && #[trigger] says_term(bin.formal(), x) implies is_block(
            x,
            time@,
            seconds as int,
            why.name(),
        ) by {
            lemma_dressed_term(bin.formal(), three, x);
            lemma_block_read(one, two, three, given, from, seconds as int, x);
            assert(x->Call_1 =~= seq![means::Term::Field(time@, None)]);
        }
    }
    proof_decl! { let ghost below = plan.formal(); }
    let set = vec![("$ws".to_owned(), bin)];
    proof_decl! { let ghost all = set@; }
    let made = plan.map(set);
    proof_decl! { let ghost node = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(all.take(1) =~= all);
        assert(dressed(r.formal(), node));
        lemma_turn(r.formal(), below, below, all, 0, 1, all);
        assert(all =~= seq![all[0]]);
        assert(starts_block(all[0], time@, seconds as int, why.name()));
    }
    r
}

/// How far apart the hop windows of some seconds start, which no page says: each size has its own
/// answer.
#[verus_spec(r =>
    ensures
        r.name() == profile.says().language + seq![':'] + "hop_step"@ + seq![':'] + int_text(seconds as int),
)]
pub(super) fn step_of(profile: &Profile, seconds: i64) -> Unknown {
    let mut why = profile.unknown("hop_step");
    let mut id = why.id.clone();
    id.push(':');
    id.push_str(&crate::eql::value::written(seconds));
    why.id = id;
    why
}

/// A row for each hop window that holds the time in a column. How far apart the windows start
/// and where the first does is open.
#[verus_spec(r =>
    ensures
        hops_over(r.formal(), plan.formal(), time@, seconds as int, (every.name(), why.name())),
)]
pub(super) fn hopped(
    plan: Plan,
    time: &str,
    seconds: i64,
    every: &Unknown,
    why: &Unknown,
    at: ByteSpan,
) -> Plan {
    let tenth = seconds / 10;
    let shown = Duration::seconds(if tenth > 1 { tenth } else { 1 });
    let step = Limit::any(every, Some(shown));
    let size = Limit::stated(Duration::seconds(seconds));
    let column = column_term(time, at);
    let from = epoch(why, at);
    proof_decl! {
        let ghost (given, steps, long, first_at) = (column, step.formal(), size.formal(), from);
        let ghost below = plan.formal();
    }
    let bare = plan.hop(column, size, step, "$ws", "$we");
    proof_decl! { let ghost one = bare.formal(); }
    let more = bare.with("origin", from);
    proof_decl! { let ghost two = more.formal(); }
    let r = more.at(at, &[]);
    proof! {
        assert forall|p: means::Plan| 0 < seconds && nanos(seconds as int) <= i64::MAX
            && #[trigger] says_plan(r.formal(), p) implies is_hop_over(
            p,
            below,
            time@,
            seconds as int,
            (every.name(), why.name()),
        ) by {
            lemma_dressed_plan(r.formal(), two, p);
            lemma_step_read(*every, shown.formal(), steps);
            lemma_hop_read(one, two, below, given, long, steps, first_at, p, seconds as int);
        }
    }
    r
}

verus! {

/// Whether a term is one that nobody states, of any value.
pub(super) open spec fn is_any(x: means::Term, id: Text) -> bool {
    x matches means::Term::Open(of) && of.id == id && of.candidates is None
}

/// Whether a term is read as such a one.
pub(super) open spec fn any_of(r: Term, id: Text) -> bool {
    r.formal() is Object && forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> is_any(x, id)
}

/// Whether a term is the `bin` of a column by so many seconds, from 1970 where they divide a day
/// and else from a time that is open.
pub(super) open spec fn is_block(x: means::Term, column: Text, seconds: int, id: Text) -> bool {
    x matches means::Term::Call(f, xs, false) && xs == seq![means::Term::Field(column, None)] && (
    f matches means::Function::Bin { width, origin } && width == means::Choice::Set(
        Value::Duration(nanos(seconds)),
    ) && (origin matches Some(o) && if 86_400int % seconds == 0 {
        *o == means::Term::Const(Value::Time(0))
    } else {
        is_any(*o, id)
    }))
}

/// Whether a column is `$ws` with the start of the block.
pub(super) open spec fn starts_block(
    set: (String, Term),
    column: Text,
    seconds: int,
    id: Text,
) -> bool {
    &&& set.0@ == "$ws"@
    &&& 0 < seconds && nanos(seconds) <= i64::MAX ==> forall|x: means::Term| #[trigger]
        says_term(set.1.formal(), x) ==> is_block(x, column, seconds, id)
}

/// Whether a plan has the block's start beside each row of another.
pub(super) open spec fn tumbles(
    j: formal::Json,
    from: formal::Json,
    column: Text,
    seconds: int,
    id: Text,
) -> bool {
    exists|set: (String, Term)| #[trigger]
        starts_block(set, column, seconds, id) && sets_turned(j, from, seq![set])
}

/// Whether a plan is the hop windows of another's rows: how far apart they start and where the
/// first does is open.
pub(super) open spec fn is_hop_over(
    p: means::Plan,
    from: formal::Json,
    column: Text,
    seconds: int,
    ids: (Text, Text),
) -> bool {
    p matches means::Plan::Hop { input, time, size, step, origin, partial, start, end } && {
        &&& says_plan(from, *input)
        &&& time == means::Term::Field(column, None)
        &&& size == means::Choice::Set(nanos(seconds))
        &&& step matches means::Choice::Open(of) && of.id == ids.0 && of.candidates is None
        &&& origin matches Some(o) && is_any(o, ids.1)
        &&& partial == means::Choice::Set(DropKeep::Keep)
        &&& start == "$ws"@
        &&& end == "$we"@
    }
}

/// Whether a plan is read as that.
pub(super) open spec fn hops_over(
    j: formal::Json,
    from: formal::Json,
    column: Text,
    seconds: int,
    ids: (Text, Text),
) -> bool {
    0 < seconds && nanos(seconds) <= i64::MAX ==> forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> is_hop_over(p, from, column, seconds, ids)
}

/// Such a plan is read as one over the other's.
pub(super) proof fn lemma_hop_reads(
    j: formal::Json,
    from: formal::Json,
    column: Text,
    seconds: int,
    ids: (Text, Text),
    p: means::Plan,
)
    requires
        hops_over(j, from, column, seconds, ids),
        0 < seconds && nanos(seconds) <= i64::MAX,
        says_plan(j, p),
    ensures
        p matches means::Plan::Hop { input, .. } && says_plan(from, *input),
{
    assert(is_hop_over(p, from, column, seconds, ids));
}

/// An open object with an example is one.
proof fn lemma_shown(why: Unknown, first: formal::Json, v: formal::Json, r: formal::Json)
    requires
        first == open_json(why, formal::Json::Str("any"@)),
        put_in(first, "example"@, v, r),
    ensures
        r is Object,
        get(r, "open"@) == Some(formal::Json::Str("any"@)),
        get(r, "id"@) == Some(formal::Json::Str(why.name())),
        forall|k: Text|
            k != "open"@ && k != "id"@ && k != "reason"@ && k != "example"@ ==> #[trigger] get(
                r,
                k,
            ) is None,
{
    letters!["open" "id" "reason" "example"];
    let all = first->Object_0;
    crate::made::lemma_absent(all);
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
}

/// The step of a hop, which is open.
proof fn lemma_step_read(why: Unknown, v: formal::Json, r: formal::Json)
    requires
        put_in(open_json(why, formal::Json::Str("any"@)), "example"@, v, r),
    ensures
        form::lasting(r) matches Some(c) ==> c == means::Choice::<int>::Open(
            means::Open { id: why.name(), candidates: None },
        ),
{
    lemma_shown(why, open_json(why, formal::Json::Str("any"@)), v, r);
    letters!["open" "id" "reason" "example" "from"];
    reveal(form::lasting);
}

/// The `bin` of a column.
#[verifier::spinoff_prover]
proof fn lemma_block_read(
    one: formal::Json,
    two: formal::Json,
    three: formal::Json,
    of: Term,
    origin: Term,
    seconds: int,
    x: means::Term,
)
    requires
        one == call_json("bin"@, each(seq![of])),
        put_in(one, "width"@, Duration(nanos(seconds) as i64).formal(), two),
        put_in(two, "origin"@, origin.formal(), three),
        origin.formal() is Object,
        says_term(three, x),
        0 < nanos(seconds) <= i64::MAX,
    ensures
        x matches means::Term::Call(f, xs, false) && xs.len() == 1 && says_term(of.formal(), xs[0])
            && (f matches means::Function::Bin { width, origin: from } && width
            == means::Choice::Set(Value::Duration(nanos(seconds))) && (from matches Some(o)
            && says_term(origin.formal(), *o))),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box"
        "open" "args" "lists" "width" "origin" "part" "zone" "lower" "upper" "length" "substring"
        "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract"
        "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least"
        "greatest" "coalesce" "bin"];
    let args = seq![of];
    lemma_calls("bin"@, each(args));
    lemma_option(one, "bin"@, each(args), "width"@, get(two, "width"@)->0, two);
    lemma_option(two, "bin"@, each(args), "origin"@, origin.formal(), three);
    let deep = lemma_called(three, "bin"@, each(args), x);
    reveal(form::function_form);
    reveal(form::bin_form);
    let readers = form::readers(deep);
    assert(form::bin_form(readers, three) is Some);
    let width = Duration(nanos(seconds) as i64);
    let c = form::amount(width.formal());
    assert(c is Some);
    lemma_amount(width, c->0);
    let o = (readers.term)(origin.formal())->0;
    assert((readers.term)(origin.formal()) is Some);
    assert(says_term(origin.formal(), o)) by {
        reveal(says_term);
    }
    assert(each(args)->List_0[0] == of.formal());
}

/// The `hop` of a column.
#[verifier::spinoff_prover]
proof fn lemma_hop_read(
    one: formal::Json,
    two: formal::Json,
    from: formal::Json,
    of: Term,
    long: formal::Json,
    step: formal::Json,
    origin: Term,
    p: means::Plan,
    seconds: int,
)
    requires
        crate::made::nodes::is_node(
            one,
            "hop"@,
            seq![
                ("input"@, from),
                ("time"@, of.formal()),
                ("size"@, long),
                ("step"@, step),
                (
                    "as"@,
                    formal::Json::List(seq![formal::Json::Str("$ws"@), formal::Json::Str("$we"@)]),
                ),
            ],
        ),
        put_in(one, "origin"@, origin.formal(), two),
        long == Duration(nanos(seconds) as i64).formal(),
        0 < nanos(seconds) <= i64::MAX,
        says_plan(two, p),
    ensures
        p matches means::Plan::Hop {
            input,
            time,
            size,
            step: every,
            origin: o,
            partial,
            start,
            end,
        } && {
            &&& says_plan(from, *input)
            &&& says_term(of.formal(), time)
            &&& size == means::Choice::Set(nanos(seconds))
            &&& form::lasting(step) == Some(every)
            &&& o matches Some(o) && says_term(origin.formal(), o)
            &&& partial == means::Choice::Set(DropKeep::Keep)
            &&& start == "$ws"@
            &&& end == "$we"@
        },
{
    letters!["node" "input" "time" "size" "step" "as" "origin" "partial" "hop"];
    let ends = formal::Json::List(seq![formal::Json::Str("$ws"@), formal::Json::Str("$we"@)]);
    let of_node = seq![
        ("input"@, from),
        ("time"@, of.formal()),
        ("size"@, long),
        ("step"@, step),
        ("as"@, ends),
    ];
    lemma_node(one, "hop"@, of_node);
    assert(of_node[0].0 == "input"@ && of_node[1].0 == "time"@ && of_node[2].0 == "size"@
        && of_node[3].0 == "step"@ && of_node[4].0 == "as"@);
    assert(get(two, "partial"@) == get(one, "partial"@));
    assert(get(one, "partial"@) is None);
    lemma_hop_says(two, p);
    if let means::Plan::Hop { size, .. } = p {
        lemma_lasting(Duration(nanos(seconds) as i64), size);
    }
    let names = form::names(ends)->0;
    assert(names[0] == "$ws"@ && names[1] == "$we"@);
}

/// Where the blocks of a tumbling window start: 1970 where they divide a day, else what the
/// environment has.
pub(super) open spec fn grid(e: Env, seconds: int, id: Text) -> Value {
    if 86_400int % seconds == 0 {
        Value::Time(0)
    } else {
        (e.opened)(id).value
    }
}

/// The start of the block of a time.
pub(super) open spec fn block_start(t: int, size: int, origin: int) -> int {
    origin + (t - origin) / size * size
}

/// The starts of the hop windows that a time is in, each once.
pub(super) open spec fn hop_starts(t: int, size: int, step: int, origin: int) -> Seq<int> {
    let (low, high) = ((t - size - origin) / step + 1, (t - origin) / step);
    Seq::new(
        if high < low {
            0
        } else {
            (high - low + 1) as nat
        },
        |k: int| origin + (low + k) * step,
    )
}

/// A row with the start of its window.
pub(super) open spec fn started(t: Tuple, start: int) -> Tuple {
    Tuple { row: with(t.row, "$ws"@, Value::Time(start)), ..t }
}

/// A row with both ends of its window.
pub(super) open spec fn bounded(t: Tuple, start: int, size: int) -> Tuple {
    Tuple {
        row: with(with(t.row, "$ws"@, Value::Time(start)), "$we"@, Value::Time(start + size)),
        ..t
    }
}

/// Whether a row has its time in a column.
pub(super) open spec fn timed(row: Record, column_of: Text, t: int) -> bool {
    column(Value::Map(row), column_of) == Value::Time(t)
}

/// The value of the block's column.
#[verifier::spinoff_prover]
proof fn lemma_block_worth(
    w: World,
    set: (String, Term),
    name: Text,
    seconds: int,
    id: Text,
    s: Scope,
    t: int,
    origin: int,
)
    requires
        starts_block(set, name, seconds, id),
        0 < seconds && nanos(seconds) <= i64::MAX,
        timed(s.row, name, t),
        grid(w.env, seconds, id) == Value::Time(origin),
        fits(block_start(t, nanos(seconds), origin)),
    ensures
        worth(w, set.1, s, Value::Time(block_start(t, nanos(seconds), origin))),
{
    let size = nanos(seconds);
    let out = Value::Time(block_start(t, size, origin));
    assert forall|x: means::Term| #[trigger] says_term(set.1.formal(), x) implies gives(
        w,
        x,
        s,
        out,
    ) by {
        assert(is_block(x, name, seconds, id));
        let f = x->Call_0;
        let o = *(f->Bin_origin->0);
        let y = means::Term::Field(name, None);
        let v = Value::Time(t);
        lemma_plain_gives(w, y, s, v);
        assert(gives(w, o, s, Value::Time(origin))) by {
            if 86_400int % seconds == 0 {
                lemma_plain_gives(w, o, s, Value::Time(0));
            } else {
                lemma_any_value(w, o->Open_0, s);
            }
        }
        assert forall|here: Scope| #[trigger] alike(here, s) implies call(
            w.env,
            f,
            seq![v],
            false,
            inner_of(w, f, here),
        ) == Ok::<Value, Stop>(out) by {
            assert(term(w, o, here) == Ok::<Value, Stop>(Value::Time(origin))) by {
                reveal(gives);
            }
            lemma_alone(v);
            reveal(call);
            reveal(function);
        }
        lemma_call_gives(w, f, seq![y], s, seq![v], out);
    }
}

/// The rows of a tumbling window: each row once, with the start of the block that has its time.
/// Every row has a time (`times`) that the column holds.
pub(super) proof fn lemma_tumbled_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    name: Text,
    seconds: int,
    id: Text,
    origin: int,
    p: means::Plan,
    at: Scope,
    s: Scope,
    times: spec_fn(Record) -> int,
) -> (source: (means::Plan, Scope))
    requires
        tumbles(j, from, name, seconds, id),
        0 < seconds && nanos(seconds) <= i64::MAX,
        grid(w.env, seconds, id) == Value::Time(origin),
        says_plan(j, p),
        within(at, s),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        (table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> timed((#[trigger] rows[i]).row, name, times(rows[i].row))
                && fits(block_start(times(rows[i].row), nanos(seconds), origin))) ==> table(
            w,
            p,
            at,
        ) == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple| started(t, block_start(times(t.row), nanos(seconds), origin)),
                ),
            ),
        },
{
    let size = nanos(seconds);
    let set = choose|set: (String, Term)| #[trigger]
        starts_block(set, name, seconds, id) && sets_turned(j, from, seq![set]);
    let columns = seq![set];
    let start = |row: Record| block_start(times(row), size, origin);
    let values = |row: Record| seq![Value::Time(start(row))];
    let good = |row: Record| timed(row, name, times(row)) && fits(start(row));
    assert forall|row: Record| #[trigger] good(row) implies turned_told(
        w,
        columns,
        s,
        row,
        values(row),
    ) by {
        assert forall|i: int, b: int|
            #![trigger columns[i], pairs_with(columns, values(row)).take(b)]
            0 <= b <= i < columns.len() implies worth(
            w,
            columns[i].1,
            Scope { row: over(row, pairs_with(columns, values(row)).take(b)), ..s },
            values(row)[i],
        ) by {
            assert(pairs_with(columns, values(row)).take(b) =~= Seq::empty());
            lemma_block_worth(w, set, name, seconds, id, Scope { row, ..s }, times(row), origin);
        }
    }
    let source = lemma_turned_rows(w, j, from, columns, p, at, s, values, good);
    if let Ok(rows) = table(w, source.0, source.1) {
        let m = |t: Tuple| started(t, block_start(times(t.row), size, origin));
        assert forall|i: int| 0 <= i < rows.len() implies turned(columns, values)(
            #[trigger] rows[i],
        ) == m(rows[i]) by {
            let t = rows[i];
            let more = pairs_with(columns, values(t.row));
            assert(more.drop_last() =~= Seq::empty());
            assert(more.last() == ("$ws"@, Value::Time(start(t.row))));
            reveal_with_fuel(over, 2);
        }
        assert(rows.map_values(turned(columns, values)) =~= rows.map_values(m));
        if forall|i: int|
            0 <= i < rows.len() ==> timed((#[trigger] rows[i]).row, name, times(rows[i].row))
                && fits(block_start(times(rows[i].row), size, origin)) {
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        }
    }
    source
}

/// The step that the environment has for an open one.
proof fn lemma_step_taken(e: Env, id: Text, step: int)
    requires
        (e.opened)(id).value == Value::Duration(step),
    ensures
        taken(e, means::Choice::<int>::Open(means::Open { id, candidates: None })) == step,
{
    assert(step.word() == Value::Duration(step));
}

/// The rows of a hop window: each row once for every window that holds its time, with both ends
/// of the window.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_hopped_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    name: Text,
    seconds: int,
    ids: (Text, Text),
    step: int,
    origin: int,
    p: means::Plan,
    at: Scope,
    times: spec_fn(Record) -> int,
)
    requires
        hops_over(j, from, name, seconds, ids),
        0 < seconds && nanos(seconds) <= i64::MAX,
        0 < step,
        (w.env.opened)(ids.0).value == Value::Duration(step),
        (w.env.opened)(ids.1).value == Value::Time(origin),
        says_plan(j, p),
        table(w, *p->Hop_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> timed((#[trigger] rows[i]).row, name, times(rows[i].row)),
    ensures
        p matches means::Plan::Hop { input, .. } && says_plan(from, *input) && table(w, p, at)
            == match table(w, *input, at.part(0)) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(
                spread(rows, hop_rows(times, nanos(seconds), step, origin)),
            ),
        },
{
    let size = nanos(seconds);
    assert(is_hop_over(p, from, name, seconds, ids));
    hop_is(w, p, at);
    lemma_step_taken(w.env, ids.0, step);
    let y = means::Term::Field(name, None);
    let own = at.part(9);
    let o = p->Hop_origin->0;
    lemma_any_value(w, o->Open_0, own.part(0));
    assert(term(w, o, own.part(0)) == Ok::<Value, Stop>(Value::Time(origin))) by {
        reveal(gives);
        assert(alike(own.part(0), own.part(0)));
    }
    if let Ok(rows) = table(w, *p->Hop_input, at.part(0)) {
        let of = hop_rows(times, size, step, origin);
        let all = rows.map_values(of);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] reading(w, y)(
            own.part(1).on(i as nat, rows[i].row),
        ) == Ok::<Value, Stop>(Value::Time(times(rows[i].row))) by {
            let here = own.part(1).on(i as nat, rows[i].row);
            let when = times(rows[i].row);
            lemma_plain_gives(w, y, here, Value::Time(when));
            reveal(gives);
            assert(alike(here, here));
        }
        lemma_hop_table(
            rows,
            reading(w, y),
            size,
            step,
            origin,
            DropKeep::Keep,
            w.run.times(),
            ("$ws"@, "$we"@),
            own.part(1),
            times,
        );
    }
}

/// The table of a `hop` that keeps every window of rows that have a time.
proof fn lemma_hop_table(
    table: Table,
    time: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    at: Scope,
    times: spec_fn(Record) -> int,
)
    requires
        0 < size,
        0 < step,
        partial is Keep,
        names == ("$ws"@, "$we"@),
        forall|i: int|
            0 <= i < table.len() ==> #[trigger] time(at.on(i as nat, table[i].row)) == Ok::<
                Value,
                Stop,
            >(Value::Time(times(table[i].row))),
    ensures
        nodes::hop(table, time, size, step, origin, partial, run, names, at) == Ok::<Table, Stop>(
            spread(table, hop_rows(times, size, step, origin)),
        ),
{
    let of = hop_rows(times, size, step, origin);
    let all = table.map_values(of);
    let f = |i: int|
        {
            let t = table[i];
            match time(at.on(i as nat, t.row)) {
                Err(stop) => Err(stop),
                Ok(v) => match one(v) {
                    Value::Time(when) if step > 0 && size > 0 => {
                        let (low, high) = (
                            down(when - size - origin, step) + 1,
                            down(when - origin, step),
                        );
                        let windows = Seq::new(
                            if high < low {
                                0
                            } else {
                                (high - low + 1) as nat
                            },
                            |k: int| origin + (low + k) * step,
                        );
                        let judged = windows.filter(
                            |start: int|
                                partial is Keep || ((run.start matches Some(s) ==> s <= start) && (
                                run.end matches Some(e) ==> start + size <= e)),
                        );
                        Ok(
                            judged.map_values(
                                |start: int|
                                    Tuple {
                                        row: with(
                                            with(t.row, names.0, Value::Time(start)),
                                            names.1,
                                            Value::Time(start + size),
                                        ),
                                        ..t
                                    },
                            ),
                        )
                    },
                    _ => Ok(Seq::empty()),
                },
            }
        };
    assert(nodes::hop(table, time, size, step, origin, partial, run, names, at) == each_row(
        table.len(),
        f,
    )) by {
        reveal(nodes::hop);
    }
    assert forall|i: int| 0 <= i < table.len() implies #[trigger] f(i) == Ok::<Seq<Tuple>, Stop>(
        all[i],
    ) by {
        let t = table[i];
        let when = times(t.row);
        assert(time(at.on(i as nat, t.row)) == Ok::<Value, Stop>(Value::Time(when)));
        let windows = hop_starts(when, size, step, origin);
        lemma_filter_every(
            windows,
            |start: int|
                partial is Keep || ((run.start matches Some(s) ==> s <= start) && (
                run.end matches Some(e) ==> start + size <= e)),
        );
        assert(f(i) is Ok);
        assert(f(i)->Ok_0 =~= all[i]);
    }
    lemma_all_rows_given(table.len(), f, all);
    assert(all.take(table.len() as int) =~= all);
}

/// The rows of one row for the hop windows that hold it.
pub(super) open spec fn hop_rows(
    times: spec_fn(Record) -> int,
    size: int,
    step: int,
    origin: int,
) -> spec_fn(Tuple) -> Seq<Tuple> {
    |t: Tuple|
        hop_starts(times(t.row), size, step, origin).map_values(
            |start: int| bounded(t, start, size),
        )
}

/// A filter that everything passes changes nothing.
proof fn lemma_filter_every<T>(of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|x: T| #[trigger] p(x),
    ensures
        of.filter(p) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_filter_every(of.drop_last(), p);
        assert(p(of.last()));
        assert(of.drop_last().push(of.last()) =~= of);
    }
}

} // verus!
