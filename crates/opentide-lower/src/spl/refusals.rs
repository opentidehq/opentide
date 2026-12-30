//! What the proof of `refused.rs` says: when Splunk refuses a window, how far a value goes from the
//! start of the run, and that a term stops the run where a condition holds.
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

use super::Lowering;
use super::meaning::{On, terms};
use super::plain::When;
use super::refused::Refusal;
use super::time::Step;
use super::times::{
    after_part, asked_name, digits_alone, end_read, first_part, goes, held, lemma_cut_moment,
    lemma_leading, lemma_no_unit, lemma_seconds_same, lemma_step_goes, reachable, run_held,
    says_step, takes, white_refused,
};
use super::windowed::lemma_beside_times;
use crate::called::{comes_out, lemma_call_worth, lemma_calls, made_call};
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::indexed::compared;
use crate::made::nodes::{
    each_row, is_node, lemma_count, lemma_keep_says, lemma_set, lemma_values_says, says_order,
};
use crate::made::{
    call_json, each, each_says, lemma_absent, lemma_there, says, says_function, says_plan,
    says_term, terms_say,
};
use crate::told::lookup::lemma_nothing_set;
use crate::told::{
    alike, gives, kept, lemma_any_tells, lemma_filter_tells, lemma_keep_none_tells, tells,
    true_when, worth,
};
use crate::words::PastKeep;
use opentide_semantics::canonical::{get, has_key, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table as Rows, taken};
use opentide_semantics::form::{coalesce_form, function_form, readers};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means;
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::value::{Text, Value as Held};

verus! {

/// What the lowering says of when Splunk refuses something is that it does where `so`.
pub(super) open spec fn refusal_says(of: Refusal, w: World, so: bool) -> bool {
    match of {
        Refusal::Never => !so,
        Refusal::Always => so,
        Refusal::When(p) => forall|sc: Scope| #[trigger] true_when(w, p, sc, so),
    }
}

/// Whether one of the first `n` terms of the window has a value that Splunk refuses.
pub(super) open spec fn some_refused(on: On, times: Seq<When>, n: int) -> bool {
    exists|i: int|
        0 <= i < n && read_word(#[trigger] times[i]) && terms::refused(on, times[i].value@)
}

/// Whether a term's word is one that is read.
pub(super) open spec fn read_word(of: When) -> bool {
    terms::known_word(of.word@) || terms::by_index(of.word@)
}

/// One term more.
pub(super) proof fn lemma_one_more(on: On, times: Seq<When>, i: int)
    requires
        0 <= i < times.len(),
    ensures
        some_refused(on, times, i + 1) == (some_refused(on, times, i) || read_word(times[i])
            && terms::refused(on, times[i].value@)),
{
    if some_refused(on, times, i) {
        let k = choose|k: int|
            0 <= k < i && read_word(#[trigger] times[k]) && terms::refused(on, times[k].value@);
        assert(read_word(times[k]));
    }
}

/// What the lowering takes for granted of the values of the terms of the window.
pub(super) open spec fn asked_times(me: Lowering, on: On, w: World, times: Seq<When>) -> bool {
    &&& me.timely(on, w)
    &&& terms::whole_run(on)
    &&& forall|i: int| 0 <= i < times.len() ==> reachable(on, (#[trigger] times[i]).value@)
}

/// The end that a term sets, as the lowering reads it, and the start of the run where there is no
/// term.
pub(super) open spec fn end_value(on: On, of: Option<&When>) -> Held {
    match of {
        Some(t) => end_read(on, asked_name(t.word@), t.value@),
        None => Held::Time(on.now),
    }
}

/// What the lowering takes for granted of a start and an end.
pub(super) open spec fn asked_ends(
    me: Lowering,
    on: On,
    w: World,
    from: When,
    to: Option<&When>,
) -> bool {
    &&& me.timely(on, w)
    &&& terms::whole_run(on)
    &&& reachable(on, from.value@)
    &&& to matches Some(t) ==> reachable(on, t.value@)
    &&& !(end_value(on, Some(&from)) is List)
}

/// What a value without the white space behind it says of the end it sets.
pub(super) open spec fn cut_says(on: On, cut: Text, v: Held) -> bool {
    &&& run_held(on)
    &&& forall|least: int, most: int| #[trigger]
        is_back(cut, least, most) ==> (v matches Held::Time(at) && on.now - most * terms::nanos()
            <= at <= on.now - least * terms::nanos())
    &&& digits_alone(cut) && digits_value(cut) <= 2147483647 ==> v == Held::Time(
        digits_value(cut) * terms::nanos(),
    )
}

/// It says so of a value that Splunk does not refuse for its white space.
pub(super) proof fn lemma_cut_says(on: On, of: Option<&When>, cut: Text)
    requires
        terms::whole_run(on),
        match of {
            Some(t) => reachable(on, t.value@) && !white_refused(t.value@) && cut
                == terms::without_white_behind(t.value@),
            None => cut == "now"@ && run_held(on),
        },
    ensures
        cut_says(on, cut, end_value(on, of)),
{
    reveal_strlit("now");
    reveal_strlit("now()");
    terms::lemma_whole_run(on);
    lemma_leading(cut);
    match of {
        Some(t) => {
            lemma_cut_moment(on, t.value@);
        },
        None => {
            lemma_now_cut();
            assert(terms::written_at(on, cut) == Some(on.now));
            assert(reachable(on, cut));
        },
    }
}

/// `now` has no white space behind it.
pub(super) proof fn lemma_now_cut()
    ensures
        terms::without_white_behind("now"@) == "now"@,
{
    reveal_strlit("now");
}

/// Whether the end is before the start in every run, or in none, for two values without the white
/// space behind them.
pub(super) open spec fn order_says(start: Text, end: Text, so: bool) -> bool {
    forall|on: On, w: World, a: Held, b: Held|
        #![trigger cut_says(on, start, a), cut_says(on, end, b), compared(w.env, w.module.tokenizers, means::Op::Lt, b, a)]
        cut_says(on, start, a) && cut_says(on, end, b) ==> compared(
            w.env,
            w.module.tokenizers,
            means::Op::Lt,
            b,
            a,
        ) == so
}

/// Of two values that only go back, the one that goes further is before.
pub(super) proof fn lemma_order_back(
    start: Text,
    end: Text,
    first: (int, int),
    last: (int, int),
    so: bool,
)
    requires
        is_back(start, first.0, first.1),
        is_back(end, last.0, last.1),
        if so {
            first.1 < last.0
        } else {
            first.0 >= last.1
        },
    ensures
        order_says(start, end, so),
{
    assert forall|on: On, w: World, a: Held, b: Held|
        #![trigger cut_says(on, start, a), cut_says(on, end, b), compared(w.env, w.module.tokenizers, means::Op::Lt, b, a)]
        cut_says(on, start, a) && cut_says(on, end, b) implies compared(
        w.env,
        w.module.tokenizers,
        means::Op::Lt,
        b,
        a,
    ) == so by {
        lemma_beside_times(w.env, w.module.tokenizers, b->Time_0, a->Time_0);
    }
}

/// A small number of seconds is before each end that goes back a little: a run starts long after.
pub(super) proof fn lemma_order_small(start: Text, end: Text, last: (int, int))
    requires
        digits_alone(start),
        digits_value(start) <= 536870912,
        is_back(end, last.0, last.1),
        last.1 <= 536870912,
    ensures
        order_says(start, end, false),
{
    assert forall|on: On, w: World, a: Held, b: Held|
        #![trigger cut_says(on, start, a), cut_says(on, end, b), compared(w.env, w.module.tokenizers, means::Op::Lt, b, a)]
        cut_says(on, start, a) && cut_says(on, end, b) implies compared(
        w.env,
        w.module.tokenizers,
        means::Op::Lt,
        b,
        a,
    ) == false by {
        lemma_beside_times(w.env, w.module.tokenizers, b->Time_0, a->Time_0);
    }
}

/// Two numbers of seconds are in the order of the numbers.
pub(super) proof fn lemma_order_numbers(start: Text, end: Text)
    requires
        digits_alone(start),
        digits_value(start) <= 2147483647,
        digits_alone(end),
        digits_value(end) <= 2147483647,
    ensures
        order_says(start, end, digits_value(start) > digits_value(end)),
{
    let so = digits_value(start) > digits_value(end);
    assert forall|on: On, w: World, a: Held, b: Held|
        #![trigger cut_says(on, start, a), cut_says(on, end, b), compared(w.env, w.module.tokenizers, means::Op::Lt, b, a)]
        cut_says(on, start, a) && cut_says(on, end, b) implies compared(
        w.env,
        w.module.tokenizers,
        means::Op::Lt,
        b,
        a,
    ) == so by {
        lemma_beside_times(w.env, w.module.tokenizers, b->Time_0, a->Time_0);
    }
}

/// One of two conditions.
pub(super) proof fn lemma_either(
    w: World,
    any: Predicate,
    one: Predicate,
    other: Predicate,
    sc: Scope,
    a: bool,
    b: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(any.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![one, other],
                ps,
            )),
        true_when(w, one, sc, a),
        true_when(w, other, sc, b),
    ensures
        true_when(w, any, sc, a || b),
{
    assert forall|p: means::Predicate| #[trigger] says(any.formal(), p) implies tells(
        w,
        p,
        sc,
        a || b,
    ) by {
        if let means::Predicate::Any(ps) = p {
            let hold = seq![a, b];
            assert(says(seq![one, other][0].formal(), ps[0]));
            assert(says(seq![one, other][1].formal(), ps[1]));
            lemma_any_tells(w, ps, sc, hold);
            if a {
                assert(hold[0]);
            }
            if b {
                assert(hold[1]);
            }
        }
    }
}

/// The time that a value comes to from the start of the run, for the theorem of
/// [`back`](super::refused).
pub(super) open spec fn started(on: On, text: Text) -> bool {
    &&& terms::whole_run(on)
    &&& run_held(on)
    &&& held(on, text, on.now)
}

/// An instant on the way of a modifier, so many seconds before the start of the run.
pub(super) open spec fn near_at(
    on: On,
    text: Text,
    rest: Text,
    cur: int,
    least: int,
    most: int,
) -> bool {
    &&& held(on, rest, cur)
    &&& terms::relative(on, rest, cur) == terms::relative(on, text, on.now)
    &&& on.now - most * terms::nanos() <= cur <= on.now - least * terms::nanos()
}

/// Whether the rest of a modifier is read from an instant so near the start of the run.
#[verifier::opaque]
pub(super) open spec fn near(text: Text, rest: Text, least: int, most: int) -> bool {
    forall|on: On| #[trigger]
        started(on, text) ==> exists|cur: int| #[trigger] near_at(on, text, rest, cur, least, most)
}

/// At the start of a modifier it is the start of the run.
pub(super) proof fn lemma_near_start(text: Text)
    ensures
        near(text, text, 0, 0),
{
    reveal(near);
    assert forall|on: On| #[trigger] started(on, text) implies exists|cur: int| #[trigger]
        near_at(on, text, text, cur, 0, 0) by {
        assert(near_at(on, text, text, on.now, 0, 0));
    }
}

/// Whether a part goes back by at least so many seconds, and by no more than so many.
pub(super) open spec fn goes_back(step: Step, least: int, most: int) -> bool {
    forall|at: int, next: int| #[trigger]
        goes(step, at, next) ==> at - most * terms::nanos() <= next <= at - least * terms::nanos()
}

/// One part further.
pub(super) proof fn lemma_near_step(
    text: Text,
    rest: Text,
    part: Step,
    least: int,
    most: int,
    less: int,
    more: int,
)
    requires
        near(text, rest, least, most),
        rest.len() > 0,
        says_step(part, rest[0], first_part(rest)),
        takes(part),
        goes_back(part, less, more),
    ensures
        near(text, after_part(rest), least + less, most + more),
{
    reveal(near);
    assert forall|on: On| #[trigger] started(on, text) implies exists|cur: int| #[trigger]
        near_at(on, text, after_part(rest), cur, least + less, most + more) by {
        let cur = choose|cur: int| #[trigger] near_at(on, text, rest, cur, least, most);
        let next = lemma_step_goes(on, rest, part, cur);
        assert(goes(part, cur, next));
        assert(near_at(on, text, after_part(rest), next, least + less, most + more));
    }
}

/// At the end of the modifier, it is the instant that the whole gives.
pub(super) proof fn lemma_near_end(on: On, text: Text, least: int, most: int)
    requires
        near(text, Seq::empty(), least, most),
        started(on, text),
    ensures
        terms::relative(on, text, on.now) matches Some(at) && on.now - most * terms::nanos() <= at
            <= on.now - least * terms::nanos(),
{
    reveal(near);
    let cur = choose|cur: int| #[trigger] near_at(on, text, Seq::empty(), cur, least, most);
}

/// Whether a value goes back from the start of the run by so many seconds.
pub(super) open spec fn is_back(value: Text, least: int, most: int) -> bool {
    &&& !digits_alone(value)
    &&& forall|on: On| #[trigger]
        reachable(on, value) && terms::whole_run(on) ==> (terms::written_at(on, value) matches Some(
            at,
        ) && on.now - most * terms::nanos() <= at <= on.now - least * terms::nanos())
}

/// `now` is the start of the run.
pub(super) proof fn lemma_now_back(value: Text)
    requires
        value == "now"@ || value == "now()"@,
        terms::without_white_behind(value) == value,
    ensures
        is_back(value, 0, 0),
{
    reveal_strlit("now");
    reveal_strlit("now()");
    lemma_leading(value);
    assert(value[0] == 'n');
}

/// A modifier whose parts go back does, with an `s` behind it where it has no unit.
pub(super) proof fn lemma_is_back(value: Text, text: Text, least: int, most: int)
    requires
        terms::without_white_behind(value) == value,
        value != "now"@,
        value != "now()"@,
        value.len() > 0,
        value[0] == '+' || value[0] == '-' || value[0] == '@',
        near(text, Seq::empty(), least, most),
        text == value || text == value.push('s') && value.len() > 1 && value[0] == '-'
            && digits_alone(value.skip(1)),
    ensures
        is_back(value, least, most),
{
    lemma_leading(value);
    assert forall|on: On| #[trigger] reachable(on, value) && terms::whole_run(on) implies (
    terms::written_at(on, value) matches Some(at) && on.now - most * terms::nanos() <= at <= on.now
        - least * terms::nanos()) by {
        terms::lemma_whole_run(on);
        if text == value {
            lemma_held_start(on, value);
            assert(started(on, text));
            lemma_near_end(on, text, least, most);
            assert(terms::seconds_off(value) is None) by {
                if terms::seconds_off(value) is Some {
                    lemma_no_relative(on, value);
                }
            }
        } else {
            lemma_seconds_same(on, value);
            assert(started(on, text));
            lemma_near_end(on, text, least, most);
        }
    }
}

/// A sign and digits without a unit are no offset.
proof fn lemma_no_relative(on: On, value: Text)
    requires
        value.len() > 1,
        value[0] == '+' || value[0] == '-',
        leading(value.skip(1)) == value.len() - 1,
    ensures
        terms::relative(on, value, on.now) is None,
        digits_value(value.skip(1)) <= i64::MAX && run_held(on) ==> held(on, value, on.now),
{
    let tail = value.skip(1);
    let many = value.len() - 1;
    assert(tail.skip(many) =~= Seq::empty());
    assert(tail.skip(many).take(0) =~= Seq::empty());
    assert(tail.take(many) =~= tail);
    lemma_no_unit();
}

/// What a value is assumed to stay within says so of it as a modifier too.
proof fn lemma_held_start(on: On, value: Text)
    requires
        terms::without_white_behind(value) == value,
        reachable(on, value),
    ensures
        held(on, value, on.now),
{
    reveal_strlit("now");
    reveal_strlit("now()");
    lemma_leading(value);
    if terms::seconds_off(value) is Some {
        lemma_no_relative(on, value);
    }
}

/// Whether the rest of a modifier is held from some instant, for whoever asks for the whole.
#[verifier::opaque]
pub(super) open spec fn onward(text: Text, rest: Text) -> bool {
    forall|on: On| #[trigger]
        reachable(on, text) ==> exists|cur: int| #[trigger] held(on, rest, cur)
}

/// At the start it is.
pub(super) proof fn lemma_onward_start(text: Text)
    requires
        terms::without_white_behind(text) == text,
    ensures
        onward(text, text),
{
    reveal(onward);
    assert forall|on: On| #[trigger] reachable(on, text) implies exists|cur: int| #[trigger]
        held(on, text, cur) by {
        lemma_held_start(on, text);
    }
}

/// One part further.
pub(super) proof fn lemma_onward_step(text: Text, rest: Text, part: Step)
    requires
        onward(text, rest),
        rest.len() > 0,
        says_step(part, rest[0], first_part(rest)),
        takes(part),
    ensures
        onward(text, after_part(rest)),
{
    reveal(onward);
    assert forall|on: On| #[trigger] reachable(on, text) implies exists|cur: int| #[trigger]
        held(on, after_part(rest), cur) by {
        let cur = choose|cur: int| #[trigger] held(on, rest, cur);
        let next = lemma_step_goes(on, rest, part, cur);
    }
}

/// An offset too long for 64 bits is one that nobody asks for.
pub(super) proof fn lemma_onward_far(text: Text, rest: Text, part: Step)
    requires
        onward(text, rest),
        rest.len() > 0,
        says_step(part, rest[0], first_part(rest)),
        takes(part),
        forall|at: int, next: int| !#[trigger] goes(part, at, next),
    ensures
        forall|on: On| !#[trigger] reachable(on, text),
{
    reveal(onward);
    assert forall|on: On| !#[trigger] reachable(on, text) by {
        if reachable(on, text) {
            let cur = choose|cur: int| #[trigger] held(on, rest, cur);
            let next = lemma_step_goes(on, rest, part, cur);
            assert(goes(part, cur, next));
        }
    }
}

// ---- A term that stops the run
/// Whether a term has this value wherever it stands.
pub(super) open spec fn all_worth(w: World, of: Term, v: Held) -> bool {
    forall|sc: Scope| #[trigger] worth(w, of, sc, v)
}

/// Whether a condition is so wherever it stands.
pub(super) open spec fn all_true(w: World, of: Predicate, so: bool) -> bool {
    forall|sc: Scope| #[trigger] true_when(w, of, sc, so)
}

/// Whether a term stops the run wherever it stands.
pub(super) open spec fn halts(w: World, of: Term) -> bool {
    forall|x: means::Term, sc: Scope|
        #![trigger says_term(of.formal(), x), term(w, x, sc)]
        says_term(of.formal(), x) ==> term(w, x, sc) == Err::<Held, Stop>(Stop::Run)
}

/// The names of what a proof tells apart.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The `coalesce` of a module.
spec fn coalesce() -> means::Function {
    means::Function::Coalesce { empty: means::Choice::Set(false) }
}

/// `coalesce` without options.
proof fn lemma_coalesce_made(args: Seq<Term>, r: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("coalesce"@, each(args)), f)),
    ensures
        made_call(r, coalesce(), args),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == coalesce() && terms_say(each(args), xs)) by {
        letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args" "empty"];
        lemma_calls("coalesce"@, each(args));
        reveal(says_function);
        reveal(function_form);
        reveal(coalesce_form);
    }
}

/// Beside no value, the other is the first that is there.
proof fn lemma_coalesce_out(e: Env, v: Held)
    requires
        v is Missing || v is Time,
    ensures
        comes_out(e, coalesce(), seq![Held::Missing, v], v),
{
    let given = seq![Held::Missing, v];
    assert(given.drop_last() =~= seq![Held::Missing]);
    assert(seq![Held::Missing].drop_last() =~= Seq::<Held>::empty());
    assert forall|inner: spec_fn(int, Held) -> Fate<Held>| #[trigger]
        opentide_semantics::function::call(e, coalesce(), given, false, inner) == Ok::<Held, Stop>(
            v,
        ) by {
        reveal(opentide_semantics::function::call);
        assert(given.map_values(|v: Held| opentide_semantics::value::one(v)) =~= given);
        let left = given.filter(
            |v: Held|
                !(v is Missing) && !(taken(e, means::Choice::<bool>::Set(false)) && v == Held::Str(
                    Seq::empty(),
                )),
        );
        reveal_with_fuel(Seq::filter, 3);
        if v is Missing {
            assert(left =~= Seq::empty());
        } else {
            assert(left =~= seq![v]);
        }
    }
}

/// The JSON of a `keep` of no row that fails past it is read as one.
pub(super) proof fn lemma_keeps_none(j: formal::Json, input: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 0u32.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, formal::Json::List(Seq::empty())),
                ("past"@, PastKeep::Fail.formal()),
            ],
        ),
    ensures
        keeps_none(p, input),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep" "missing_key" "list_key" "open"];
    let of = seq![
        ("input"@, input),
        ("n"@, 0u32.formal()),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, formal::Json::List(Seq::empty())),
        ("past"@, PastKeep::Fail.formal()),
    ];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    lemma_keep_says(j, p);
    lemma_count(0, p->Keep_n);
    lemma_set::<PastKeep>(PastKeep::Fail, p->Keep_past);
    let order = p->Keep_order;
    let empty = formal::Json::List(Seq::empty());
    reveal(says_order);
    let deep = choose|deep: nat| #[trigger]
        opentide_semantics::form::order(readers(deep), empty) == Some(order);
    reveal(opentide_semantics::form::order);
    assert(!has_key(empty, "open"@));
    assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// A `keep` of no row that fails past it: what its plan is.
pub(super) open spec fn keeps_none(p: means::Plan, input: formal::Json) -> bool {
    p matches means::Plan::Keep { input: q, n, per, order, ties, past } && says_plan(input, *q) && n
        == means::Choice::Set(0nat) && per.terms.len() == 0 && order == means::Choice::Set(
        Seq::<means::OrderKey>::empty(),
    ) && past == means::Choice::Set(PastKeep::Fail)
}

/// The one row that a condition of the run is asked over.
pub(super) open spec fn one_row(p: means::Plan) -> bool {
    p matches means::Plan::Values { columns, rows } && rows.len() == 1 && rows[0].len() == 1
        && rows[0][0] == means::Term::Const(Held::Bool(true))
}

/// It has a row.
proof fn lemma_one_row(w: World, p: means::Plan, at: Scope)
    requires
        one_row(p),
    ensures
        table(w, p, at) matches Ok(rows) && rows.len() == 1,
{
    reveal(table);
    reveal(opentide_semantics::meaning::written);
    reveal(opentide_semantics::meaning::terms);
    reveal(term);
    reveal_with_fuel(opentide_semantics::env::each_row, 2);
    reveal_with_fuel(opentide_semantics::env::each, 2);
    if let means::Plan::Values { columns, rows } = p {
        let own = at.part(9);
        let first = opentide_semantics::meaning::terms(w, rows[0], own.part(0));
        assert(term(w, rows[0][0], own.part(0).part(0)) == Ok::<Held, Stop>(Held::Bool(true)));
        assert(first matches Ok(values) && values.len() == 1);
        assert(opentide_semantics::meaning::written(w, columns, rows, own) matches Ok(of)
            && of.len() == 1);
    }
}

/// What the code writes of a `keep` of no row that fails past it is read as one.
pub(super) proof fn lemma_one_kept(j: formal::Json, input: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 0u32.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, formal::Json::List(Seq::empty())),
                ("past"@, PastKeep::Fail.formal()),
            ],
        ),
    ensures
        keeps_none_of(p),
        says_plan(input, *p->Keep_input),
{
    lemma_keeps_none(j, input, p);
}

/// The row that the code writes is read as one.
pub(super) proof fn lemma_values(
    j: formal::Json,
    columns: formal::Json,
    rows: Seq<Vec<Term>>,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(j, "values"@, seq![("columns"@, columns), ("rows"@, each_row(rows))]),
        rows.len() == 1,
        rows[0]@.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(rows[0]@[0].formal(), x) ==> x == means::Term::Const(Held::Bool(true)),
    ensures
        one_row(p),
{
    letters!["node" "columns" "rows" "values"];
    let of = seq![("columns"@, columns), ("rows"@, each_row(rows))];
    let all = seq![("node"@, formal::Json::Str("values"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "rows"@) == member(all, "rows"@));
    lemma_values_says(j, p);
    if let means::Plan::Values { rows: read, .. } = p {
        let written = each_row(rows)->List_0;
        assert(written[0] == each(rows[0]@));
        assert(terms_say(written[0], read[0]));
        assert(each(rows[0]@)->List_0[0] == rows[0]@[0].formal());
        assert(says_term(rows[0]@[0].formal(), read[0][0]));
    }
}

/// What [`stopped`](super::refused) made: what the first of two terms gives, which is the column
/// of a `keep` of no row, over a filter of one.
pub(super) open spec fn guards(x: means::Term, on: Predicate) -> bool {
    x matches means::Term::Scalar(p, c, params) && params.len() == 0 && (
    *p matches means::Plan::Keep { input, .. } && keeps_none_of(*p) && (
    *input matches means::Plan::Filter { input: row, condition } && one_row(*row) && says(
        on.formal(),
        condition,
    )))
}

/// A `keep` of no row that fails past it, of whatever input.
pub(super) open spec fn keeps_none_of(p: means::Plan) -> bool {
    p matches means::Plan::Keep { n, per, order, past, .. } && n == means::Choice::Set(0nat)
        && per.terms.len() == 0 && order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        && past == means::Choice::Set(PastKeep::Fail)
}

/// What a plan's one value is, where nothing is passed in, by what its table is.
proof fn lemma_scalar_is(w: World, x: means::Term, at: Scope)
    requires
        x matches means::Term::Scalar(_, _, params) && params.len() == 0,
    ensures
        x matches means::Term::Scalar(p, _, _) && match table(
            w,
            *p,
            Scope { row: Seq::empty(), ..at.part(1).given(Seq::empty()) },
        ) {
            Err(stop) => term(w, x, at) == Err::<Held, Stop>(stop),
            Ok(rows) => rows.len() == 0 ==> term(w, x, at) == Ok::<Held, Stop>(Held::Missing),
        },
{
    reveal(term);
    reveal(table);
    reveal(opentide_semantics::meaning::sets);
    if let means::Term::Scalar(p, c, params) = x {
        lemma_nothing_set(w, params, at.part(0));
    }
}

/// Such a term stops the run where its condition is true, and has no value where it is not.
proof fn lemma_guards(w: World, x: means::Term, on: Predicate, so: bool, at: Scope)
    requires
        guards(x, on),
        all_true(w, on, so),
    ensures
        term(w, x, at) == if so {
            Err::<Held, Stop>(Stop::Run)
        } else {
            Ok(Held::Missing)
        },
{
    lemma_scalar_is(w, x, at);
    if let means::Term::Scalar(p, c, params) = x {
        let given = Seq::<(Text, Held)>::empty();
        let sc = Scope { row: Seq::empty(), ..at.part(1).given(given) };
        if let means::Plan::Keep { input, .. } = *p {
            lemma_keep_none_tells(w, *p, sc);
            if let means::Plan::Filter { input: row, condition } = *input {
                lemma_one_row(w, *row, sc.part(0).part(0));
                let holds = |r: opentide_semantics::value::Record| so;
                assert forall|here: Scope| #[trigger]
                    tells(w, condition, here, holds(here.row)) by {
                    assert(true_when(w, on, here, so));
                }
                lemma_filter_tells(w, *input, sc.part(0), holds);
                let rows = table(w, *row, sc.part(0).part(0))->Ok_0;
                assert(kept(rows, holds).len() == if so {
                    1int
                } else {
                    0
                }) by {
                    reveal_with_fuel(Seq::filter, 2);
                    assert(rows.drop_last() =~= Seq::empty());
                }
                let left = table(w, *input, sc.part(0));
                assert(left == Ok::<Rows, Stop>(kept(rows, holds)));
                let out = table(w, *p, sc);
                assert(so ==> out == Err::<Rows, Stop>(Stop::Run));
                assert(!so ==> (out matches Ok(none) && none.len() == 0));
            }
        }
    }
}

/// A term behind such a one stops the run where the condition is true, and else is what it was.
pub(super) proof fn lemma_stopped(w: World, r: Term, guard: Term, of: Term, on: Predicate)
    requires
        forall|x: means::Term| #[trigger] says_term(guard.formal(), x) ==> guards(x, on),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![guard, of]),
                xs,
            ) && says_function(call_json("coalesce"@, each(seq![guard, of])), f)),
    ensures
        all_true(w, on, true) ==> halts(w, r),
        all_true(w, on, false) ==> forall|v: Held| #[trigger]
            all_worth(w, of, v) && (v is Missing || v is Time) ==> all_worth(w, r, v),
{
    let args = seq![guard, of];
    lemma_coalesce_made(args, r);
    if all_true(w, on, true) {
        assert forall|x: means::Term, sc: Scope|
            #![trigger says_term(r.formal(), x), term(w, x, sc)]
            says_term(r.formal(), x) implies term(w, x, sc) == Err::<Held, Stop>(Stop::Run) by {
            let xs = x->Call_1;
            assert(each(args)->List_0[0] == guard.formal());
            assert(says_term(guard.formal(), xs[0]));
            lemma_guards(w, xs[0], on, true, sc.part(0));
            reveal(term);
            reveal(opentide_semantics::meaning::terms);
            reveal_with_fuel(opentide_semantics::env::each, 3);
        }
    }
    if all_true(w, on, false) {
        assert forall|v: Held| #[trigger]
            all_worth(w, of, v) && (v is Missing || v is Time) implies all_worth(w, r, v) by {
            assert forall|sc: Scope| #[trigger] worth(w, r, sc, v) by {
                assert(worth(w, guard, sc, Held::Missing)) by {
                    assert forall|x: means::Term| #[trigger]
                        says_term(guard.formal(), x) implies gives(w, x, sc, Held::Missing) by {
                        reveal(gives);
                        assert forall|here: Scope| #[trigger] alike(here, sc) implies (term(
                            w,
                            x,
                            here,
                        ) matches Ok(u) && u == Held::Missing) by {
                            lemma_guards(w, x, on, false, here);
                        }
                    }
                }
                assert(worth(w, of, sc, v));
                lemma_coalesce_out(w.env, v);
                lemma_call_worth(w, r, coalesce(), args, sc, seq![Held::Missing, v], v);
            }
        }
    }
}

} // verus!
