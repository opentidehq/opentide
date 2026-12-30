//! Stages that set several fields of each event, each from what the event held
//! before.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, call_json, each, open_json, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{alike as alike_scopes, gives, second, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{cased, cased_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, open_name, other};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::in_the_run;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::lowercased;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::unchanged;
#[cfg(verus_keep_ghost)]
use super::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::chain::closed;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, lemma_last_name, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::{
    Each, Says, Shape, alike, asked, changes, event_of, fit, holds_field, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::{May, all_alike, behind};

verus! {

/// The values of several fields, one by one.
pub open spec fn each_of(says: spec_fn(int) -> Says, n: nat) -> Each {
    |q: Asked| Seq::new(n, |k: int| says(k)(q))
}

/// Whether `to` is what an event holds once the fields have these values.
pub open spec fn writes(
    names: Names,
    s: Shape,
    fields: Seq<(Text, bool)>,
    says: spec_fn(int) -> Says,
    to: spec_fn(Ground, Event) -> Event,
) -> bool {
    forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) ==> {
            let was = event_of(ground(w), s.query, s.cols, row);
            alike(
                to(ground(w), was),
                with_all(
                    was,
                    fields,
                    each_of(says, fields.len())(asked(ground(w), s.query, s.cols, row)),
                ),
            )
        }
}

/// A stage that does that to each event sets the fields.
pub proof fn lemma_sets_as(
    names: Names,
    s: Shape,
    fields: Seq<(Text, bool)>,
    says: spec_fn(int) -> Says,
    to: spec_fn(Ground, Event) -> Event,
)
    requires
        writes(names, s, fields, says, to),
    ensures
        sets_as(names, s, fields, each_of(says, fields.len()), made_by(to)),
{
    let values = each_of(says, fields.len());
    let does = made_by(to);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            does,
            was,
            with_all(was, fields, values(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let was = event_of(g, s.query, s.cols, row);
        assert(does(g, was, to(g, was)));
    }
}

/// What a field holds once some are set: the value that stands last for its name,
/// and what it held where none does.
pub proof fn lemma_with_named(e: Event, fields: Seq<(Text, bool)>, values: Seq<Value>, name: Text)
    ensures
        ({
            let i = last_of(columns_of(fields), column_of(name));
            &&& i >= 0 ==> i < fields.len() && fields[i].0 == name && with_all(e, fields, values)(
                name,
            ) == values[i]
            &&& i < 0 ==> with_all(e, fields, values)(name) == e(name) && forall|k: int|
                0 <= k < fields.len() ==> (#[trigger] fields[k]).0 != name
        }),
{
    lemma_last_name(fields, name);
}

/// Setting fields looks into no list function.
pub proof fn lemma_sets_in_keeps(cols: Layout, fields: Seq<(Text, bool)>)
    ensures
        sets_in(cols, fields).elements == cols.elements,
    decreases fields.len(),
{
    if fields.len() > 0 {
        lemma_sets_in_keeps(cols, fields.drop_last());
    }
}

// ---- lowercase()
/// A value in lower case: `lower()` of a text, and nothing for what has none. Which
/// letters it lowers is the profile's `unicode_case`.
pub open spec fn lowered(e: Env, v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(
            if second(e, "cql:unicode_case"@) {
                s.map_values(|c: char| ascii_lower(c))
            } else {
                unicode_lower(s, false)
            },
        ),
        None => Value::Missing,
    }
}

/// It is what `lower()` of the page says.
pub proof fn lemma_lowered_is(q: Asked, v: Value)
    ensures
        lowered(q.env, v) == cased_of(q, false, v),
{
    reveal_strlit("cql:");
    reveal_strlit("unicode_case");
    reveal_strlit("cql:unicode_case");
    assert(open_name("unicode_case"@) =~= "cql:unicode_case"@);
    if let Some(s) = as_text(v) {
        assert(s.map_values(|c: char| ascii_lower(c)) =~= cased(q, false, s) || !other(
            q,
            "unicode_case"@,
        ));
    }
}

/// What a field holds behind `lowercase()` is what a field may hold.
pub proof fn lemma_lowered_settled(e: Env, v: Value)
    ensures
        settled(lowered(e, v)),
{
    reveal_with_fuel(one, 1);
}

/// What the function `lower` of a module gives, in either of the two cases.
proof fn lemma_lower_call(
    e: Env,
    case: means::Choice<Case>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) == v,
        taken(e, case) == Case::Ascii || taken(e, case) == Case::Simple,
    ensures
        call(e, means::Function::Lower { case }, seq![v], false, inner) == Ok::<Value, Stop>(
            match as_text(v) {
                Some(s) => Value::Str(
                    if taken(e, case) == Case::Ascii {
                        s.map_values(|c: char| ascii_lower(c))
                    } else {
                        unicode_lower(s, false)
                    },
                ),
                None => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    assert(own[0] == v);
    if v is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    } else if v is List {
        assert(own[0] is List);
        assert(some_list(own, 0));
        assert(!some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
    }
}

/// The term of `lowercase()` for a value.
pub proof fn lemma_lowered_worth(
    w: World,
    of: Term,
    first: Term,
    made: Term,
    why: Unknown,
    case: formal::Json,
    at: Scope,
    v: Value,
)
    requires
        worth(w, of, at, v),
        one(v) == v,
        first.formal() == call_json("lower"@, each(seq![of])),
        why.name() == "cql:unicode_case"@,
        case == open_json(
            why,
            formal::Json::List(seq![formal::Json::Str("simple"@), formal::Json::Str("ascii"@)]),
        ),
        put_in(first.formal(), "case"@, case, made.formal()),
    ensures
        worth(w, made, at, lowered(w.env, v)),
{
    let args = seq![of];
    let u = lowered(w.env, v);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("lower");
        reveal_strlit("case");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("lower"@, each(args));
        lemma_option(first.formal(), "lower"@, each(args), "case"@, case, made.formal());
        let deep = lemma_called(made.formal(), "lower"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        reveal(form::function_form);
        reveal(form::lower_form);
        let c = f->Lower_case;
        Case::Simple.lemma_reads();
        Case::Ascii.lemma_reads();
        assert(Case::Simple.formal() == formal::Json::Str("simple"@));
        assert(Case::Ascii.formal() == formal::Json::Str("ascii"@));
        lemma_open_option::<Case>(why, Case::Simple, Case::Ascii, c);
        lemma_arguments_give(w, args, xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike_scopes(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_lower_call(w.env, c, v, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], u);
    }
}

/// What `lowercase()` gives a field.
pub open spec fn lowered_field(name: Text) -> Says {
    |q: Asked| lowered(q.env, field(q, name))
}

/// The term of `lowercase()` for a field, and what a field holds after it.
pub proof fn lemma_lowered_field(
    names: Names,
    query: Text,
    cols: Layout,
    name: Text,
    read: Term,
    first: Term,
    lower: Term,
    value: Term,
    why: Unknown,
    case: formal::Json,
)
    requires
        name.len() > 0,
        worth_there(names, query, cols, read, |q: Asked| field(q, name)),
        first.formal() == call_json("lower"@, each(seq![read])),
        why.name() == "cql:unicode_case"@,
        case == open_json(
            why,
            formal::Json::List(seq![formal::Json::Str("simple"@), formal::Json::Str("ascii"@)]),
        ),
        put_in(first.formal(), "case"@, case, lower.formal()),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> says_term(lower.formal(), x),
    ensures
        worth_there(names, query, cols, value, lowered_field(name)),
        holds_field(names, query, cols, lowered_field(name), false),
{
    let was = |q: Asked| field(q, name);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        value,
        here,
        lowered_field(name)(asked(ground(w), query, cols, here.row)),
    ) by {
        assert(worth(w, read, here, was(asked(ground(w), query, cols, here.row))));
        lemma_lowered_here(w, query, cols, name, read, first, lower, why, case, here);
        let v = lowered_field(name)(asked(ground(w), query, cols, here.row));
        assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            assert(says_term(lower.formal(), x));
        }
    }
    lemma_lowered_holds(names, query, cols, name);
}

/// The term of `lowercase()` in one row.
proof fn lemma_lowered_here(
    w: World,
    query: Text,
    cols: Layout,
    name: Text,
    read: Term,
    first: Term,
    lower: Term,
    why: Unknown,
    case: formal::Json,
    here: Scope,
)
    requires
        name.len() > 0,
        sound(ground(w), query, cols, here.row),
        worth(w, read, here, field(asked(ground(w), query, cols, here.row), name)),
        first.formal() == call_json("lower"@, each(seq![read])),
        why.name() == "cql:unicode_case"@,
        case == open_json(
            why,
            formal::Json::List(seq![formal::Json::Str("simple"@), formal::Json::Str("ascii"@)]),
        ),
        put_in(first.formal(), "case"@, case, lower.formal()),
    ensures
        worth(w, lower, here, lowered_field(name)(asked(ground(w), query, cols, here.row))),
{
    let q = asked(ground(w), query, cols, here.row);
    lemma_field_settled(ground(w), query, cols, here.row, name);
    lemma_lowered_worth(w, read, first, lower, why, case, here, field(q, name));
}

/// What a field holds behind `lowercase()` is what a field may hold.
proof fn lemma_lowered_holds(names: Names, query: Text, cols: Layout, name: Text)
    ensures
        holds_field(names, query, cols, lowered_field(name), false),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = lowered_field(name)(asked(ground(w), query, cols, row));
        settled(v)
    } by {
        let q = asked(ground(w), query, cols, row);
        lemma_lowered_settled(q.env, field(q, name));
    }
}

/// What those fields hold behind `lowercase()` is what the page says.
pub proof fn lemma_lowercase_writes(names: Names, s: Shape, named: Seq<Text>)
    ensures
        writes(names, s, unnumbered(named), |k: int| lowered_field(named[k]), lowercased(named)),
{
    let says = |k: int| lowered_field(named[k]);
    let to = lowercased(named);
    let fields = unnumbered(named);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        alike(
            to(ground(w), was),
            with_all(
                was,
                fields,
                each_of(says, fields.len())(asked(ground(w), s.query, s.cols, row)),
            ),
        )
    } by {
        let g = ground(w);
        let was = event_of(g, s.query, s.cols, row);
        let q = asked(g, s.query, s.cols, row);
        let values = each_of(says, fields.len())(q);
        let new = with_all(was, fields, values);
        assert forall|n: Text| n.len() > 0 implies #[trigger] to(g, was)(n) == #[trigger] new(
            n,
        ) by {
            lemma_with_named(was, fields, values, n);
            let i = last_of(columns_of(fields), column_of(n));
            assert(was(n) == field(q, n));
            if i >= 0 {
                assert(named[i] == n);
                assert(named.contains(n));
                lemma_lowered_is(in_the_run(g), was(n));
                assert(values[i] == lowered(q.env, field(q, n)));
                if was(n) is Missing {
                    assert(as_text(was(n)) is None) by {
                        reveal_with_fuel(one, 1);
                    }
                }
            } else {
                assert(!named.contains(n)) by {
                    if named.contains(n) {
                        let k = named.index_of(n);
                        assert(fields[k].0 == n);
                    }
                }
            }
        }
    }
}

/// A stage that leaves the events leaves what may come of a flow.
pub proof fn lemma_stays(may: May)
    requires
        closed(may),
    ensures
        behind(may, unchanged()) == may,
{
    let after = behind(may, unchanged());
    assert forall|g: Ground, x: Events| #[trigger] after(g, x) == may(g, x) by {
        if may(g, x) {
            assert(all_alike(x, x));
            assert(unchanged()(g, x, x));
        }
        if after(g, x) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                may(g, before) && #[trigger] unchanged()(g, before, made) && all_alike(made, x);
            assert(made == before);
        }
    }
    assert(after =~= may);
}

} // verus!
