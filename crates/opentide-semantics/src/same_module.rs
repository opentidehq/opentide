//! The alert, and so the whole module, reads the same in the canonical form.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::*;
#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::defaults as word;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::kept::*;
#[cfg(verus_keep_ghost)]
use crate::module::{Alert, Choice, Hours, Module};
#[cfg(verus_keep_ghost)]
use crate::same::{lemma_parts, same};
#[cfg(verus_keep_ghost)]
use crate::same_part::*;
#[cfg(verus_keep_ghost)]
use crate::same_plan::*;
#[cfg(verus_keep_ghost)]
use crate::same_term::{lemma_only_any, lemma_predicate, lemma_term, lemma_term_is_no_row};
#[cfg(verus_keep_ghost)]
use crate::value::Text;
use crate::words::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

same! {
    /// One of its calendars.
    lemma_calendar(r, q, j) of [calendar(j)] => [calendar(canonical(j))],
    when [true],
    keys ["start" "zone"],
    words [Grammar],
    {
        reveal(calendar);
        reveal(free_9);
        lemma_free(j, "in"@);
        lemma_free(j, "text"@);
        lemma_only_any(j);
        reveal(clock_time);
        if get(j, "start"@) is Some {
            lemma_kind(get(j, "start"@)->0);
        }
    }
}

verus! {

/// Readers of no plan, predicate or term.
spec fn no_readers() -> Readers {
    Readers { plan: |j: Json| None, predicate: |j: Json| None, term: |j: Json| None }
}

/// Its calendars.
proof fn lemma_calendars(v: Json)
    requires
        is_plain(v),
        calendars(v) is Some,
    ensures
        calendars(canonical(v)) == calendars(v),
{
    let read = |c: Json| calendar(c);
    let deep = depth(canonical(v));
    let none = no_readers();
    assert forall|c: Json| fits_in(c, deep) && (#[trigger] read(c)) is Some implies read(
        canonical(c),
    ) == read(c) by {
        lemma_calendar(none, none, c);
    }
    lemma_all(v, read, read, deep);
}

/// The days of the month on which hours start.
proof fn lemma_dates(v: Json)
    requires
        is_plain(v),
        dates(v) is Some,
    ensures
        dates(canonical(v)) == dates(v),
{
    let read = |d: Json| month_day(d);
    let deep = depth(canonical(v));
    assert forall|d: Json| fits_in(d, deep) && (#[trigger] read(d)) is Some implies read(
        canonical(d),
    ) == read(d) by {
        reveal(month_day);
        lemma_simple();
        lemma_kind(d);
    }
    lemma_all(v, read, read, deep);
}

} // verus!

same! {
    /// The times it runs at.
    lemma_timing(r, q, j) of [timing(j)] => [timing(canonical(j))],
    when [!has_key(j, "name"@)],
    keys ["every"],
    words [],
    {
        reveal(timing);
        lemma_times(j);
        if get(j, "times"@) is Some {
            lemma_calendars(get(j, "times"@)->0);
        }
    }
}

same! {
    /// When it runs.
    #[verifier::rlimit(60)]
    lemma_schedule(r, q, j) of [schedule(j)] => [schedule(canonical(j))],
    when [true],
    keys ["delay" "ends" "lookback" "reruns" "snap" "stream"],
    words [Edges],
    {
        reveal(schedule);
        reveal(free_9);
        lemma_free(j, "begins"@);
        letters!["begins" "delay" "edges" "ends" "every" "lookback" "name" "reruns" "snap" "stream" "times"];
        lemma_only_any(j);
        lemma_edges(j);
        word::lemma_edges_closed();
        word::lemma_edges_right_open();
        if get(j, "stream"@) is Some {
            lemma_kind(get(j, "stream"@)->0);
        } else {
            reveal(utc_time);
            if get(j, "begins"@) is Some {
                lemma_kind(get(j, "begins"@)->0);
            }
            if get(j, "ends"@) is Some {
                lemma_kind(get(j, "ends"@)->0);
            }
            lemma_lacks(j, seq!["every"@, "times"@, "begins"@, "ends"@, "lookback"@, "reruns"@, "delay"@, "snap"@, "edges"@], "name"@);
            lemma_timing(r, q, j);
        }
    }
}

same! {
    /// The hours it is active.
    lemma_hours(r, q, j) of [hours(j)] => [hours(canonical(j))],
    when [true],
    keys ["days" "from" "to" "zone"],
    words [],
    {
        reveal(hours);
        reveal(free_9);
        lemma_free(j, "dates"@);
        reveal(starting_days);
        if get(j, "dates"@) is Some {
            lemma_dates(get(j, "dates"@)->0);
        }
        lemma_only_any(j);
    }
}

same! {
    /// What its rows must number.
    lemma_trigger_test(r, q, j) of [trigger(j)] => [trigger(canonical(j))],
    when [true],
    keys ["op" "count"],
    words [TriggerOp],
    {
        reveal(trigger);
        lemma_only_any(j);
    }
}

same! {
    /// How many alerts it raises at most.
    lemma_cap(r, q, j) of [cap(r, j)] => [cap(q, canonical(j))],
    when [true],
    keys ["n" "order"],
    words [PastCap],
    {
        reveal(cap);
        letters!["n" "node" "order" "past" "per"];
        lemma_lacks(j, seq!["n"@, "per"@, "order"@, "past"@], "node"@);
        lemma_only_any(j);
        lemma_per(j);
        lemma_past(j);
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// Which alerts are the same one.
    #[verifier::rlimit(40)]
    lemma_dedup(r, q, j) of [dedup(r, j)] => [dedup(q, canonical(j))],
    when [true],
    keys ["open_for" "at_most" "by" "for"],
    words [],
    {
        reveal(dedup);
        lemma_only_any(j);
        let long = |l: Json| lasting(l);
        assert(carries(long, long, below(j)));
        if get(j, "for"@) is Some && or_null(get(j, "for"@)->0, long) is Some {
            lemma_or_null(get(j, "for"@)->0, long, long, below(j));
        }
        if get(j, "by"@) is Some {
            lemma_kind(get(j, "by"@)->0);
        }
    }
}

same! {
    /// What an alert uses up.
    lemma_consumes(r, q, j) of [consumes(r, j)] => [consumes(q, canonical(j))],
    when [true],
    keys [],
    words [],
    {
        reveal(consumes);
        letters!["node" "per"];
        lemma_lacks(j, seq!["per"@], "node"@);
        lemma_only_any(j);
        lemma_per(j);
    }
}

same! {
    /// What holds alerts back.
    #[verifier::rlimit(40)]
    lemma_suppression(r, q, j) of [suppression(r, j)] => [suppression(q, canonical(j))],
    when [true],
    keys ["for" "by" "what" "missing_key"],
    words [MissingKey ListKey],
    {
        reveal(suppression);
        reveal(keyed_by);
        letters!["by" "for" "missing_key" "node" "what"];
        lemma_lacks(j, seq!["by"@, "missing_key"@, "what"@, "for"@], "node"@);
        lemma_only_any(j);
        lemma_list_key(j);
        lemma_kind(get(j, "what"@)->0);
    }
}

same! {
    /// A limit of the vendor on alerts.
    lemma_guardrail(r, q, j) of [guardrail(j)] => [guardrail(canonical(j))],
    when [true],
    keys ["n" "of"],
    words [],
    {
        reveal(guardrail);
        letters!["n" "node" "of" "per"];
        lemma_lacks(j, seq!["n"@, "per"@, "of"@], "node"@);
        lemma_only_any(j);
        lemma_per(j);
    }
}

same! {
    /// A limit no node states.
    lemma_bound(r, q, j) of [bound(j)] => [bound(canonical(j))],
    when [true],
    keys ["name" "max"],
    words [],
    {
        reveal(bound);
        letters!["at"];
        lemma_only_any(j);
        lemma_silent(j, "at"@);
    }
}

verus! {

/// What an alert and a module hold besides.
proof fn lemma_alert_parts(r: Readers, q: Readers, deep: nat)
    requires
        agree(r, q, deep),
    ensures
        forall|v: Json|
            #![trigger schedule(canonical(v))]
            fits_in(v, deep) && schedule(v) is Some ==> schedule(canonical(v)) == schedule(v),
        forall|v: Json|
            #![trigger trigger(canonical(v))]
            fits_in(v, deep) && trigger(v) is Some ==> trigger(canonical(v)) == trigger(v),
        forall|v: Json|
            #![trigger cap(q, canonical(v))]
            fits_in(v, deep) && cap(r, v) is Some ==> cap(q, canonical(v)) == cap(r, v),
        forall|v: Json|
            #![trigger dedup(q, canonical(v))]
            fits_in(v, deep) && dedup(r, v) is Some ==> dedup(q, canonical(v)) == dedup(r, v),
        forall|v: Json|
            #![trigger consumes(q, canonical(v))]
            fits_in(v, deep) && consumes(r, v) is Some ==> consumes(q, canonical(v)) == consumes(
                r,
                v,
            ),
        forall|v: Json|
            #![trigger suppression(q, canonical(v))]
            fits_in(v, deep) && suppression(r, v) is Some ==> suppression(q, canonical(v))
                == suppression(r, v),
        forall|v: Json|
            #![trigger all_hours(canonical(v))]
            fits_in(v, deep) && all_hours(v) is Some ==> all_hours(canonical(v)) == all_hours(v),
        forall|v: Json|
            #![trigger guardrails(canonical(v))]
            fits_in(v, deep) && guardrails(v) is Some ==> guardrails(canonical(v)) == guardrails(v),
        forall|v: Json|
            #![trigger bounds(canonical(v))]
            fits_in(v, deep) && bounds(v) is Some ==> bounds(canonical(v)) == bounds(v),
        forall|v: Json|
            #![trigger pairs(canonical(v), q.term)]
            fits_in(v, deep) && pairs(v, r.term) is Some ==> pairs(canonical(v), q.term) == pairs(
                v,
                r.term,
            ),
{
    let schedule_read = |v: Json| schedule(v);
    let schedule_again = |v: Json| schedule(v);
    assert(carries(schedule_read, schedule_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] schedule_read(v)) is Some implies schedule_again(
            canonical(v),
        ) == schedule_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_schedule(r, q, v);
        }
    }
    let trigger_read = |v: Json| trigger(v);
    let trigger_again = |v: Json| trigger(v);
    assert(carries(trigger_read, trigger_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] trigger_read(v)) is Some implies trigger_again(
            canonical(v),
        ) == trigger_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_trigger_test(r, q, v);
        }
    }
    let cap_read = |v: Json| cap(r, v);
    let cap_again = |v: Json| cap(q, v);
    assert(carries(cap_read, cap_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] cap_read(v)) is Some implies cap_again(canonical(v))
            == cap_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_cap(r, q, v);
        }
    }
    let dedup_read = |v: Json| dedup(r, v);
    let dedup_again = |v: Json| dedup(q, v);
    assert(carries(dedup_read, dedup_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] dedup_read(v)) is Some implies dedup_again(canonical(v))
            == dedup_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_dedup(r, q, v);
        }
    }
    let consumes_read = |v: Json| consumes(r, v);
    let consumes_again = |v: Json| consumes(q, v);
    assert(carries(consumes_read, consumes_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] consumes_read(v)) is Some implies consumes_again(
            canonical(v),
        ) == consumes_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_consumes(r, q, v);
        }
    }
    let suppression_read = |v: Json| suppression(r, v);
    let suppression_again = |v: Json| suppression(q, v);
    assert(carries(suppression_read, suppression_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] suppression_read(v)) is Some implies suppression_again(
            canonical(v),
        ) == suppression_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_suppression(r, q, v);
        }
    }
    let hours_read = |v: Json| hours(v);
    let hours_again = |v: Json| hours(v);
    assert(carries(hours_read, hours_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] hours_read(v)) is Some implies hours_again(canonical(v))
            == hours_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_hours(r, q, v);
        }
    }
    let guardrail_read = |v: Json| guardrail(v);
    let guardrail_again = |v: Json| guardrail(v);
    assert(carries(guardrail_read, guardrail_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] guardrail_read(v)) is Some implies guardrail_again(
            canonical(v),
        ) == guardrail_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_guardrail(r, q, v);
        }
    }
    let bound_read = |v: Json| bound(v);
    let bound_again = |v: Json| bound(v);
    assert(carries(bound_read, bound_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] bound_read(v)) is Some implies bound_again(canonical(v))
            == bound_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_bound(r, q, v);
        }
    }
    assert forall|v: Json|
        #![trigger schedule(canonical(v))]
        fits_in(v, deep) && schedule(v) is Some implies schedule(canonical(v)) == schedule(v) by {
        assert(schedule_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger trigger(canonical(v))]
        fits_in(v, deep) && trigger(v) is Some implies trigger(canonical(v)) == trigger(v) by {
        assert(trigger_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger cap(q, canonical(v))]
        fits_in(v, deep) && cap(r, v) is Some implies cap(q, canonical(v)) == cap(r, v) by {
        assert(cap_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger dedup(q, canonical(v))]
        fits_in(v, deep) && dedup(r, v) is Some implies dedup(q, canonical(v)) == dedup(r, v) by {
        assert(dedup_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger consumes(q, canonical(v))]
        fits_in(v, deep) && consumes(r, v) is Some implies consumes(q, canonical(v)) == consumes(
        r,
        v,
    ) by {
        assert(consumes_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger suppression(q, canonical(v))]
        fits_in(v, deep) && suppression(r, v) is Some implies suppression(q, canonical(v))
        == suppression(r, v) by {
        assert(suppression_read(v) is Some);
    }
    assert forall|v: Json|
        #![trigger all_hours(canonical(v))]
        fits_in(v, deep) && all_hours(v) is Some implies all_hours(canonical(v)) == all_hours(
        v,
    ) by {
        lemma_all(v, hours_read, hours_again, deep);
    }
    assert forall|v: Json|
        #![trigger guardrails(canonical(v))]
        fits_in(v, deep) && guardrails(v) is Some implies guardrails(canonical(v)) == guardrails(
        v,
    ) by {
        lemma_all(v, guardrail_read, guardrail_again, deep);
    }
    assert forall|v: Json|
        #![trigger bounds(canonical(v))]
        fits_in(v, deep) && bounds(v) is Some implies bounds(canonical(v)) == bounds(v) by {
        lemma_all(v, bound_read, bound_again, deep);
    }
    assert forall|v: Json|
        #![trigger pairs(canonical(v), q.term)]
        fits_in(v, deep) && pairs(v, r.term) is Some implies pairs(canonical(v), q.term) == pairs(
        v,
        r.term,
    ) by {
        lemma_pairs(v, r.term, q.term, deep);
    }
}

/// More than none is what an alert asks when it does not say.
proof fn lemma_more_than_none(v: Json)
    requires
        v == Json::Object(seq![("count"@, Json::Int(0)), ("op"@, str("gt"@))]),
    ensures
        trigger(v) == Some((TriggerOp::Gt, Choice::Set(0nat))),
{
    reveal(trigger);
    reveal(count);
    reveal(exactly);
    letters!["count" "op" "open" "from" "gt" "ge" "lt" "le" "eq" "ne"];
    let of = v->Object_0;
    let read = |n: Json| natural(n);
    assert(of[0].0 == "count"@ && of[1].0 == "op"@);
    assert(crate::ordered::once(of));
    crate::ordered::lemma_member(of, "count"@);
    crate::ordered::lemma_member(of, "op"@);
    assert(seq!["op"@, "count"@].contains("op"@)) by {
        assert(seq!["op"@, "count"@][0] == "op"@);
    }
    assert(seq!["op"@, "count"@].contains("count"@)) by {
        assert(seq!["op"@, "count"@][1] == "count"@);
    }
    lemma_word(TriggerOp::Gt, str("gt"@));
}

} // verus!

same! {
    /// The alert.
    #[verifier::rlimit(100)]
    lemma_alert(r, q, j) of [alert_form(r, j)] => [alert_form(q, canonical(j))],
    when [true],
    keys ["schedule" "active" "unit" "group_by" "cap" "dedup" "consumes" "suppression" "guardrails" "payload"],
    words [Unit],
    {
        reveal(alert_form);
        lemma_only_any(j);
        lemma_trigger(j);
        lemma_alert_parts(r, q, below(j));
        lemma_nothing(r.term);
        if default_of(j, "trigger"@) is Some {
            lemma_more_than_none(default_of(j, "trigger"@)->0);
        }
        if get(j, "trigger"@) is Some {
            let v = get(j, "trigger"@)->0;
            let none = Readers { plan: |j: Json| None, predicate: |j: Json| None, term: |j: Json| None };
            assert(trigger(v) is Some);
            lemma_trigger_test(none, none, v);
            assert(trigger(canonical(v)) == trigger(v));
        }
        if get(j, "guardrails"@) is Some {
            lemma_from_nothing(get(j, "guardrails"@)->0);
        }
    }
}

verus! {

/// The readers of one depth read what those of another do in the canonical
/// form, as deep as the second go.
pub proof fn lemma_agree(n: nat, m: nat, deep: nat)
    requires
        deep <= m,
    ensures
        agree(readers(n), readers(m), deep),
    decreases m,
{
    reveal_with_fuel(readers, 2);
    let r = readers(n);
    let q = readers(m);
    if n > 0 && m > 0 {
        let less = readers((n - 1) as nat);
        let least = readers((m - 1) as nat);
        assert forall|v: Json| fits_in(v, deep) implies #[trigger] agree(less, least, below(v)) by {
            reveal_with_fuel(depth, 1);
            assert(depth(canonical(v)) >= 1);
            lemma_agree((n - 1) as nat, (m - 1) as nat, below(v));
        }
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] (r.plan)(v)) is Some implies (
        q.plan)(canonical(v)) == (r.plan)(v) by {
            assert(agree(less, least, below(v)));
            lemma_plan(less, least, v);
        }
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] (r.predicate)(v)) is Some implies (
        q.predicate)(canonical(v)) == (r.predicate)(v) by {
            assert(agree(less, least, below(v)));
            lemma_predicate(less, least, v);
        }
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] (r.term)(v)) is Some implies (
        q.term)(canonical(v)) == (r.term)(v) && !is_whole_row(v) by {
            assert(agree(less, least, below(v)));
            lemma_term(less, least, v);
            lemma_term_is_no_row(less, v);
        }
    } else if m == 0 {
        assert forall|v: Json| #[trigger] fits_in(v, deep) implies false by {
            reveal_with_fuel(depth, 1);
        }
    }
}

/// The canonical form of a part of a module is the same part: what the readers of
/// any depth read in it, those that its own depth calls for read in its canonical
/// form.
pub proof fn theorem_same_part(j: Json, n: nat)
    requires
        is_plain(j),
    ensures
        ({
            let (r, q) = (readers(n), readers(depth(canonical(j))));
            &&& (r.plan)(j) is Some ==> (q.plan)(canonical(j)) == (r.plan)(j)
            &&& (r.predicate)(j) is Some ==> (q.predicate)(canonical(j)) == (r.predicate)(j)
            &&& (r.term)(j) is Some ==> (q.term)(canonical(j)) == (r.term)(j)
        }),
{
    lemma_agree(n, depth(canonical(j)), depth(canonical(j)));
}

/// The whole module, read with the readers its depth calls for.
proof fn lemma_plans(r: Readers, q: Readers, j: Json)
    requires
        is_plain(j),
        agree(r, q, below(j)),
    ensures
        get(j, "plans"@) matches Some(v) ==> by_names(v, r.plan) is Some ==> (get(
            canonical(j),
            "plans"@,
        ) matches Some(w) && by_names(w, q.plan) == by_names(v, r.plan)),
        get(j, "plans"@) is None ==> get(canonical(j), "plans"@) is None,
        get(j, "tokenizers"@) matches Some(v) ==> names_by_name(v) is Some ==> (get(
            canonical(j),
            "tokenizers"@,
        ) matches Some(w) && names_by_name(w) == names_by_name(v)),
        get(j, "tokenizers"@) is None ==> get(canonical(j), "tokenizers"@) is None,
{
    lemma_names_kept(j, "plans"@);
    lemma_names_kept(j, "tokenizers"@);
    if get(j, "plans"@) is Some && by_names(get(j, "plans"@)->0, r.plan) is Some {
        lemma_by_names(get(j, "plans"@)->0, r.plan, q.plan, below(j));
    }
    if get(j, "tokenizers"@) is Some && names_by_name(get(j, "tokenizers"@)->0) is Some {
        lemma_names_by_name(get(j, "tokenizers"@)->0);
    }
}

/// "The canonical form" of a module is a module: the same one.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub proof fn theorem_same_module(j: Json)
    requires
        module_of(j) is Some,
    ensures
        module_of(canonical(j)) == module_of(j),
{
    reveal(module_of);
    let c = canonical(j);
    let r = readers(depth(j));
    let q = readers(depth(c));
    assert(depth(c) >= 1) by {
        reveal_with_fuel(depth, 1);
    }
    lemma_agree(depth(j), depth(c), below(j));
    reveal(free_1);
    reveal(free_2);
    reveal(free_3);
    reveal(free_4);
    reveal(free_5);
    reveal(free_6);
    reveal(free_7);
    reveal(free_8);
    lemma_free(j, "mir"@);
    lemma_free(j, "language"@);
    lemma_free(j, "profile"@);
    lemma_free(j, "once"@);
    lemma_free(j, "context"@);
    lemma_free(j, "bounds"@);
    lemma_free(j, "alert"@);
    lemma_only_any(j);
    lemma_simple();
    lemma_name_lists();
    lemma_plans(r, q, j);
    lemma_alert_parts(r, q, below(j));
    crate::still::lemma_canonical_still(j);
    let alert = |a: Json| alert_form(r, a);
    let alert_again = |a: Json| alert_form(q, a);
    assert(carries(alert, alert_again, below(j))) by {
        assert forall|v: Json|
            fits_in(v, below(j)) && (#[trigger] alert(v)) is Some implies alert_again(canonical(v))
            == alert(v) by {
            lemma_agree_less(r, q, below(j), v);
            lemma_alert(r, q, v);
        }
    }
    lemma_kind(get(j, "mir"@)->0);
    lemma_or_null(get(j, "alert"@)->0, alert, alert_again, below(j));
}

/// Readers of two depths that both read a plan read the same one.
proof fn lemma_one_plan(n: nat, m: nat, v: Json)
    requires
        is_plain(v),
        (readers(n).plan)(v) is Some,
        (readers(m).plan)(v) is Some,
    ensures
        (readers(n).plan)(v) == (readers(m).plan)(v),
{
    let deep = depth(canonical(v));
    lemma_agree(n, deep, deep);
    lemma_agree(m, deep, deep);
    assert(fits_in(v, deep));
}

/// Two modules whose forms differ in what is under `alert` alone are the same but
/// for that.
pub proof fn theorem_same_but_alert(j: Json, k: Json)
    requires
        module_of(j) is Some,
        module_of(k) is Some,
        forall|name: Text| name != "alert"@ ==> #[trigger] get(k, name) == get(j, name),
    ensures
        module_of(k)->0 == (Module { alert: module_of(k)->0.alert, ..module_of(j)->0 }),
{
    reveal(module_of);
    let (m, n) = (module_of(j)->0, module_of(k)->0);
    let r = readers(depth(j));
    let q = readers(depth(k));
    reveal_strlit("alert");
    reveal_strlit("language");
    reveal_strlit("profile");
    reveal_strlit("plans");
    reveal_strlit("once");
    reveal_strlit("tokenizers");
    reveal_strlit("context");
    reveal_strlit("bounds");
    let plans = get(j, "plans"@)->0;
    let of = plans->Object_0;
    assert forall|i: int| 0 <= i < of.len() implies (r.plan)((#[trigger] of[i]).1) == (q.plan)(
        of[i].1,
    ) by {
        lemma_plain_parts(j, "plans"@);
        reveal(is_plain);
        assert((q.plan)(of[i].1) is Some);
        lemma_one_plan(depth(j), depth(k), of[i].1);
    }
    assert(n.plans =~= m.plans) by {
        let keys = of.map_values(|one: (Text, Json)| one.0);
        assert forall|name: Text| m.plans.dom().contains(name) implies m.plans[name]
            == n.plans[name] by {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == name;
            lemma_has(of, i);
        }
    }
}

/// What is under a name of a plain object is plain.
proof fn lemma_plain_parts(j: Json, name: Text)
    requires
        is_plain(j),
        get(j, name) is Some,
    ensures
        is_plain(get(j, name)->0),
{
    reveal(is_plain);
    let of = j->Object_0;
    lemma_found(of, name);
}

/// What is under a name is one of the members'.
proof fn lemma_found(of: Seq<(Text, Json)>, name: Text)
    requires
        member(of, name) is Some,
    ensures
        exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == (name, member(of, name)->0),
    decreases of.len(),
{
    if of.last().0 == name {
        assert(of[of.len() - 1] == (name, member(of, name)->0));
    } else {
        lemma_found(of.drop_last(), name);
        let i = choose|i: int|
            0 <= i < of.drop_last().len() && #[trigger] of.drop_last()[i] == (
                name,
                member(of, name)->0,
            );
        assert(of[i] == (name, member(of, name)->0));
    }
}

/// A name that a member has is under something, which is a member's.
proof fn lemma_has(of: Seq<(Text, Json)>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        member(of, of[i].0) is Some,
        exists|n: int| 0 <= n < of.len() && #[trigger] of[n] == (of[i].0, member(of, of[i].0)->0),
    decreases of.len(),
{
    if of.last().0 != of[i].0 {
        assert(of.drop_last()[i] == of[i]);
        lemma_has(of.drop_last(), i);
    }
    lemma_found(of, of[i].0);
}

} // verus!
