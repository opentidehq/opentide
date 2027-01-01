//! Facts of the meaning of the sections on documented examples. Each names the page, or the case
//! of `tests/cases/yaral.json`, that it is, and is one where a wrong meaning would answer
//! differently.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Part, Query, Sign};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::*;

#[cfg(verus_keep_ghost)]
use super::after::{Found, stage_row};
#[cfg(verus_keep_ghost)]
use super::conditions::{bounds_count, forces, stands_for};
#[cfg(verus_keep_ghost)]
use super::copies::{Copy, along};
#[cfg(verus_keep_ghost)]
use super::data::is_zero;
#[cfg(verus_keep_ghost)]
use super::groups::{Span, anchored_at, block, day, meets, nanos, tumbling_origin, within};
#[cfg(verus_keep_ghost)]
use super::reads::{assigned_from, is_table, table_var};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Root, Step, Typing, root_message, schema_field};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::{
    dotted, elements, looked, start, stepped, takes_list, unspecified,
};

verus! {

// ----- `condition` -----
/// "Bounded conditions force the associated event variable to exist ... `#var > n // where
/// n >= 0`, `#var >= m // where m > 0`"; "Unbounded conditions ... `#var >= 0`, `#var < n //
/// where n > 0`, `#var <= m // where m >= 0`" (condition syntax).
pub proof fn fact_bounded_counts()
    ensures
        bounds_count(Sign::Gt, 0),
        bounds_count(Sign::Gt, 50),
        bounds_count(Sign::Ge, 1),
        bounds_count(Sign::Ge, 5),
        !bounds_count(Sign::Ge, 0),
        !bounds_count(Sign::Lt, 50),
        !bounds_count(Sign::Le, 0),
        !bounds_count(Sign::Le, 3),
        !bounds_count(Sign::Eq, 0),
{
}

/// "`$var // equivalent to #var > 0`" is bounded and "`!$var // equivalent to #var = 0`" is
/// not (condition syntax).
pub proof fn fact_bounded_variable(query: Query, var: Part, negated: Part, e: Text)
    requires
        var.is matches Kind::Variable(x) && x@ == e,
        negated.is matches Kind::Not(of) && *of == var,
    ensures
        forces(query, var, e),
        !forces(query, negated, e),
{
    reveal_with_fuel(forces, 2);
}

/// "`$e1 or $e2` requires at least one instance of `$e1` or one instance of `$e2`" (use or in
/// the condition section): neither alone has to be there.
pub proof fn fact_or_bounds_neither(
    query: Query,
    either: Part,
    a: Part,
    b: Part,
    e1: Text,
    e2: Text,
)
    requires
        either.is matches Kind::Or(of) && of@ == seq![a, b],
        a.is matches Kind::Variable(x) && x@ == e1,
        b.is matches Kind::Variable(x) && x@ == e2,
        e1 != e2,
        !is_table(e1),
        !is_table(e2),
        !assigned_from(query, e2).contains(e1),
        !assigned_from(query, e1).contains(e2),
    ensures
        !forces(query, either, e1),
        !forces(query, either, e2),
        forces(query, a, e1),
{
    reveal_with_fuel(forces, 2);
    assert(table_var(e2)[0] == '%');
    assert(table_var(e1)[0] == '%');
    assert(!stands_for(query, e2, e1));
    assert(!stands_for(query, e1, e2));
    let of = seq![a, b];
    assert(of[1] == b && !forces(query, of[1], e1));
    assert(of[0] == a && !forces(query, of[0], e2));
}

// ----- `match` and its windows -----
/// "`by 1h`: Creates windows for each hour (for example, `[00:00:00-00:59:59]`,
/// `[01:00:00-01:59:59]`)", and the example of Alex: logins at 00:30 and 00:40 are in the first,
/// one at 01:20 in the next (windowing logic).
pub proof fn fact_hour_blocks(env: Env)
    ensures
        tumbling_origin(env, nanos(3600)) == 0,
        block(nanos(1800), nanos(3600), 0) == (Span {
            start: 0,
            end: nanos(3600),
            with_start: true,
            with_end: false,
        }),
        block(nanos(2400), nanos(3600), 0) == block(nanos(1800), nanos(3600), 0),
        block(nanos(4800), nanos(3600), 0).start == nanos(3600),
        within(block(nanos(1800), nanos(3600), 0), 0),
        !within(block(nanos(1800), nanos(3600), 0), nanos(3600)),
{
    assert(day() % nanos(3600) == 0) by (compute);
    assert(nanos(1800) / nanos(3600) == 0) by (compute);
    assert(nanos(2400) / nanos(3600) == 0) by (compute);
    assert(nanos(4800) / nanos(3600) * nanos(3600) == nanos(3600)) by (compute);
}

/// "Hop 1 (18:58 - 19:58) and Hop 2 (19:58 - 20:58)"; "An upstream producer detection has a
/// window of 19:57:54 - 20:56:54 ... it overlaps with both hop windows. This triggers two
/// composite detections" (composite detection rules), whichever ends of the windows are in them.
pub proof fn fact_a_detection_meets_two_hops(with_start: bool, with_end: bool)
    ensures
        meets(
            Span { start: nanos(68280), end: nanos(71880), with_start, with_end },
            nanos(71874),
            nanos(75414),
        ),
        meets(
            Span { start: nanos(71880), end: nanos(75480), with_start, with_end },
            nanos(71874),
            nanos(75414),
        ),
        !meets(
            Span { start: nanos(64680), end: nanos(68280), with_start, with_end },
            nanos(71874),
            nanos(75414),
        ),
{
}

/// A UDM event is at one time: a window meets it exactly where the time is in the window.
pub proof fn fact_a_point_meets_where_it_is_within(of: Span, at: int)
    ensures
        meets(of, at, at) == within(of, at),
{
}

/// "`$host over 1m after $proc`: `$proc` is the pivot; the 1-minute window starts at the `$proc`
/// timestamp"; "`$host over 5m before $alert`: `$alert` is the pivot; the 5-minute window ends
/// at the `$alert` timestamp" (windowing logic). The pivot is in its window, whatever
/// `window_edges` says of the far end.
pub proof fn fact_sliding_windows(env: Env, at: int, size: int)
    requires
        size > 0,
    ensures
        anchored_at(env, at, size, false).start == at,
        anchored_at(env, at, size, false).end == at + size,
        within(anchored_at(env, at, size, false), at),
        anchored_at(env, at, size, true).end == at,
        anchored_at(env, at, size, true).start == at - size,
        within(anchored_at(env, at, size, true), at),
        !within(anchored_at(env, at, size, false), at - 1),
        !within(anchored_at(env, at, size, true), at + 1),
{
}

/// "`""` for string, `0` for numbers, `false` for booleans, the value in position `0` for
/// enumerated types" are the zero values that `match` filters out (match syntax).
pub proof fn fact_zero_values()
    ensures
        is_zero(Value::Str(Seq::empty()), Typing::Text),
        is_zero(Value::Int(0), Typing::Int),
        is_zero(Value::Bool(false), Typing::Bool),
        is_zero(Value::Str("UNKNOWN"@), Typing::Enum(seq!["UNKNOWN"@, "YES"@])),
        !is_zero(Value::Str("YES"@), Typing::Enum(seq!["UNKNOWN"@, "YES"@])),
        !is_zero(Value::Str(seq!['h']), Typing::Text),
        !is_zero(Value::Int(1), Typing::Int),
        !is_zero(Value::Bool(true), Typing::Bool),
{
    reveal_strlit("UNKNOWN");
    reveal_strlit("YES");
    assert("YES"@.len() != "UNKNOWN"@.len());
    assert("UNKNOWN"@.skip(0) =~= "UNKNOWN"@);
    assert("UNKNOWN"@.take("UNKNOWN"@.len() as int) =~= "UNKNOWN"@);
    assert(opentide_semantics::text::starts("UNKNOWN"@.skip(0), "UNKNOWN"@));
}

/// The list of an entity's type has no value with the number 0: it starts with `ASSET`, which is
/// 1 (UDM field list). So an entity that is an asset is kept in its group, and one without a type
/// is not.
pub proof fn fact_zero_entity_type(names: Seq<Text>)
    requires
        names.len() > 0,
        !unspecified(names[0]),
        names[0].len() > 0,
    ensures
        !is_zero(Value::Str(names[0]), Typing::Enum(names)),
        is_zero(Value::Missing, Typing::Enum(names)),
{
}

// ----- Copies -----
/// `$e.principal.ip` where `principal` is a message and `ip` a repeated text, as the schema says.
pub open spec fn principal_ip(principal: Text, steps: Seq<Step>) -> bool {
    &&& schema_field(root_message(Root::Udm), seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l'])
        == Some((Typing::Message(principal), false))
    &&& schema_field(principal, seq!['i', 'p']) == Some((Typing::Text, true))
    &&& steps == seq![
        Step::Name(seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l']),
        Step::Name(seq!['i', 'p']),
    ]
}

/// The first step of `$e.principal.ip`: `principal` is no list, so it copies nothing, and the
/// walk goes on in it.
proof fn lemma_principal_step(principal: Text, steps: Seq<Step>, copy: Copy, v: Value)
    requires
        principal_ip(principal, steps),
    ensures
        along(copy, start(Root::Udm), v, Seq::empty(), Seq::empty(), steps) == along(
            copy,
            Typing::Message(principal),
            v,
            seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l'],
            seq![seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l']],
            seq![Step::Name(seq!['i', 'p'])],
        ),
        stepped(Typing::Message(principal), Step::Name(seq!['i', 'p'])) == (Typing::Text, true),
{
    let principal_name = seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l'];
    let ip = seq!['i', 'p'];
    assert(steps.skip(1) =~= seq![Step::Name(ip)]);
    assert("seconds"@ =~= seq!['s', 'e', 'c', 'o', 'n', 'd', 's']) by {
        reveal_strlit("seconds");
    }
    assert("nanos"@ =~= seq!['n', 'a', 'n', 'o', 's']) by {
        reveal_strlit("nanos");
    }
    assert(principal_name != "seconds"@ && principal_name != "nanos"@) by {
        assert(principal_name.len() != 7 && principal_name.len() != 5);
    }
    assert(ip != "seconds"@ && ip != "nanos"@) by {
        assert(ip.len() != 7 && ip.len() != 5);
    }
    assert(stepped(start(Root::Udm), steps[0]) == (Typing::Message(principal), false));
    assert(dotted(Seq::empty(), principal_name) == principal_name);
    assert(Seq::<Text>::empty().push(principal_name) =~= seq![principal_name]);
}

/// An event whose `principal.ip` has no element keeps one copy, which has no element of it, so
/// that the field reads as its zero value there: "An event with no element keeps one copy, in
/// which the field has its zero value" (profile, "lists"); `event_copy_4` of
/// `event_repeated_message` has `""` for `about.ip` (repeated fields).
pub proof fn fact_no_element_one_copy(event: Record, principal: Text, steps: Seq<Step>)
    requires
        principal_ip(principal, steps),
        looked(Value::Map(event), seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l', '.', 'i', 'p'])
            == Value::List(Seq::empty()),
    ensures
        along(Map::empty(), start(Root::Udm), Value::Map(event), Seq::empty(), Seq::empty(), steps)
            == seq![Map::<Seq<Text>, nat>::empty()],
{
    let empty = Map::<Seq<Text>, nat>::empty();
    let principal_name = seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l'];
    let ip = seq!['i', 'p'];
    lemma_principal_step(principal, steps, empty, Value::Map(event));
    let rest = seq![Step::Name(ip)];
    assert(rest.skip(1) =~= Seq::<Step>::empty());
    assert(dotted(principal_name, ip) =~= seq![
        'p',
        'r',
        'i',
        'n',
        'c',
        'i',
        'p',
        'a',
        'l',
        '.',
        'i',
        'p',
    ]);
    assert(elements(looked(Value::Map(event), dotted(principal_name, ip))).len() == 0);
    assert(!takes_list(Seq::<Step>::empty()));
    reveal_with_fuel(along, 2);
}

/// An event whose `principal.ip` has elements makes as many copies, each with one of them: "If
/// an event's repeated field contains n elements, then the query is applied on n copies of the
/// event, where each copy has one of the elements" (repeated fields). Here: where there are
/// some, none of the copies lacks the element.
pub proof fn fact_elements_make_copies(
    event: Record,
    principal: Text,
    steps: Seq<Step>,
    ips: Seq<Value>,
)
    requires
        principal_ip(principal, steps),
        looked(Value::Map(event), seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l', '.', 'i', 'p'])
            == Value::List(ips),
        ips.len() > 0,
    ensures
        along(Map::empty(), start(Root::Udm), Value::Map(event), Seq::empty(), Seq::empty(), steps)
            != seq![Map::<Seq<Text>, nat>::empty()],
{
    let empty = Map::<Seq<Text>, nat>::empty();
    let principal_name = seq!['p', 'r', 'i', 'n', 'c', 'i', 'p', 'a', 'l'];
    let ip = seq!['i', 'p'];
    let down = seq![principal_name, ip];
    lemma_principal_step(principal, steps, empty, Value::Map(event));
    let rest = seq![Step::Name(ip)];
    assert(rest.skip(1) =~= Seq::<Step>::empty());
    assert(dotted(principal_name, ip) =~= seq![
        'p',
        'r',
        'i',
        'n',
        'c',
        'i',
        'p',
        'a',
        'l',
        '.',
        'i',
        'p',
    ]);
    assert(seq![principal_name].push(ip) =~= down);
    let items = elements(looked(Value::Map(event), dotted(principal_name, ip)));
    assert(items == ips);
    assert(!takes_list(Seq::<Step>::empty()));
    let copies = along(
        empty,
        start(Root::Udm),
        Value::Map(event),
        Seq::empty(),
        Seq::empty(),
        steps,
    );
    if copies == seq![empty] {
        reveal_with_fuel(along, 2);
        reveal_with_fuel(Seq::flatten, 2);
        let first = along(
            empty.insert(down, 0nat),
            Typing::Text,
            items[0],
            Seq::empty(),
            down,
            Seq::empty(),
        );
        assert(first == seq![empty.insert(down, 0nat)]);
        assert(copies[0].dom().contains(down));
        assert(!empty.dom().contains(down));
    }
}

// ----- Stages -----
/// "The `window_start` and `window_end` are integer fields expressed in seconds since the Unix
/// epoch" (multi-stage queries): a stage's row has its window's start in seconds, and the other
/// columns as they are.
pub proof fn fact_stage_window_in_seconds(f: Found, count: Text)
    requires
        f.columns == seq![
            (
                seq!['w', 'i', 'n', 'd', 'o', 'w', '_', 's', 't', 'a', 'r', 't'],
                Value::Time(nanos(3600)),
            ),
            (count, Value::Int(4)),
        ],
        count.len() == 5,
    ensures
        stage_row(f).record == seq![
            (seq!['w', 'i', 'n', 'd', 'o', 'w', '_', 's', 't', 'a', 'r', 't'], Value::Int(3600)),
            (count, Value::Int(4)),
        ],
        stage_row(f).time is None,
{
    assert(nanos(3600) / 1_000_000_000 == 3600) by (compute);
    let start_name = seq!['w', 'i', 'n', 'd', 'o', 'w', '_', 's', 't', 'a', 'r', 't'];
    assert(start_name =~= "window_start"@) by {
        reveal_strlit("window_start");
    }
    assert(count != "window_start"@ && count != "window_end"@) by {
        reveal_strlit("window_start");
        reveal_strlit("window_end");
    }
    assert(stage_row(f).record =~= seq![(start_name, Value::Int(3600)), (count, Value::Int(4))]);
}

} // verus!
