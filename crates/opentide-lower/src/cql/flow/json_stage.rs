//! The three nodes of `parseJson()` where no later stage reads a column under the prefix:
//! a `map` that puts the object in a column of the module's own, a filter that may drop
//! what is not JSON, and a `map` that takes the column away.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, parses};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::named::on_named;
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    each_zero_or_one, json_event, json_gives, json_leaves, nameless, said_number, under,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::Nulls;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::chain::{closed, lemma_behind_closed};
#[cfg(verus_keep_ghost)]
use super::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::json_prefixed::{lemma_json_outside, lemma_made_open};
#[cfg(verus_keep_ghost)]
use super::json_written::{lemma_read_written, written_of};
#[cfg(verus_keep_ghost)]
use super::kv_stage::lemma_filtered_named;
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_fields_set, of_the_event};
#[cfg(verus_keep_ghost)]
use super::maps::{is_behind, last_of, lemma_mapped, says_map, then_holds};
#[cfg(verus_keep_ghost)]
use super::named::allows_alike;
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, alike, all_alike, asked, behind, changes, each_by, event_of, fit, flows,
    worth_there,
};

verus! {

/// The column of the object.
pub open spec fn object() -> Text {
    "$json"@
}

/// The object's column is the module's own.
proof fn lemma_object_own()
    ensures
        own(object()),
        !of_the_event(object()),
{
    reveal_strlit("$json");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(object()[1] == 'j');
    assert("$time"@[1] == 't');
}

/// The events as they were.
pub open spec fn unchanged() -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event| y == x
}

/// What else is known of a row is of the query's columns alone.
pub open spec fn of_the_query(s: Shape) -> bool {
    forall|g: Ground, row: Record, new: Record|
        #![trigger (s.also)(g, row), (s.also)(g, new)]
        (s.also)(g, row) && (forall|c: Text|
            #![trigger own(c)]
            !own(c) ==> value_at(new, c) == value_at(row, c)) ==> (s.also)(g, new)
}

/// What the module's column holds, from the environment and the field that is read.
pub type Held = spec_fn(Env, Value) -> Value;

/// The flow behind the first `map`: its rows also have in the module's column what `vee`
/// makes of the field.
pub open spec fn marked(s: Shape, from: Text, vee: Held) -> Shape {
    Shape {
        also: |g: Ground, row: Record|
            (s.also)(g, row) && value_at(row, object()) == vee(
                g.env,
                field(asked(g, s.query, s.cols, row), from),
            ),
        ..s
    }
}

/// A row that differs in the module's column alone has the same in every field, and fits
/// the columns as the other did.
proof fn lemma_own_row(g: Ground, s: Shape, row: Record, new: Record)
    requires
        fit(g, s, row),
        of_the_query(s),
        forall|c: Text| c != object() ==> value_at(new, c) == #[trigger] value_at(row, c),
    ensures
        fit(g, Shape { also: s.also, ..s }, new),
        alike(event_of(g, s.query, s.cols, row), event_of(g, s.query, s.cols, new)),
{
    lemma_object_own();
    let to = Seq::<(Text, bool)>::empty();
    assert(super::layouts::sets(row, new, to, Seq::empty())) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c)
            == value_at(row, c) by {
            assert(c != object());
        }
    }
    lemma_fields_set(g, s.query, s.cols, row, new, to, Seq::empty());
    assert(super::layouts::sets_in(s.cols, to) == s.cols);
    let x = event_of(g, s.query, s.cols, row);
    let y = event_of(g, s.query, s.cols, new);
    assert(super::layouts::with_all(x, to, Seq::empty()) =~= x);
    assert(alike(x, y)) by {
        assert forall|name: Text| name.len() > 0 implies #[trigger] x(name) == #[trigger] y(
            name,
        ) by {
            assert(y(name) == x(name));
        }
    }
    assert((s.also)(g, new)) by {
        assert((s.also)(g, row));
        assert forall|c: Text| #![trigger own(c)] !own(c) implies value_at(new, c) == value_at(
            row,
            c,
        ) by {
            assert(c != object());
        }
    }
}

/// A `map` that fills the module's column keeps the events, and their order where there
/// is none.
pub(in crate::cql) proof fn lemma_object_put(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    may: May,
    from: Text,
    vee: Held,
)
    requires
        flows(input, names, s, may),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        from.len() > 0,
        of.len() == 1,
        of[0].0@ == object(),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        worth_there(names, s.query, s.cols, of[0].1, |q: Asked| vee(q.env, field(q, from))),
    ensures
        flows(j, names, marked(s, from, vee), behind(may, each_by(unchanged()))),
{
    let t = marked(s, from, vee);
    let values: spec_fn(Asked) -> Seq<Value> = |q: Asked| seq![vee(q.env, field(q, from))];
    let none = Seq::<Text>::empty();
    let does = unchanged();
    lemma_object_own();
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        s.query,
        s.cols,
        (#[trigger] of[k]).1,
        super::fields::nth(values, k),
    ) by {
        assert(k == 0);
        assert forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names) && #[trigger] super::sound(
                ground(w),
                s.query,
                s.cols,
                here.row,
            ) implies #[trigger] crate::told::worth(
            w,
            of[k].1,
            here,
            super::fields::nth(values, k)(asked(ground(w), s.query, s.cols, here.row)),
        ) by {
            let q = asked(ground(w), s.query, s.cols, here.row);
            let says = |q: Asked| vee(q.env, field(q, from));
            assert(super::fields::nth(values, k)(q) == says(q));
        }
    }
    assert(super::maps::does_as(s, t, of, None, none, names, values, does)) by {
        assert forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
            has_plans(w, names) && fit(ground(w), s, row) && is_behind(
                row,
                new,
                of,
                values(asked(ground(w), s.query, s.cols, row)),
                None,
                none,
            ) implies fit(ground(w), t, new) && changes(
            ground(w),
            does,
            event_of(ground(w), s.query, s.cols, row),
            event_of(ground(w), t.query, t.cols, new),
        ) by {
            let g = ground(w);
            let v = vee(g.env, field(asked(g, s.query, s.cols, row), from));
            assert(asked(g, s.query, s.cols, row).env == g.env);
            let set = of.map_values(|one: (String, Term)| one.0@);
            assert(set =~= seq![object()]);
            assert forall|c: Text| #[trigger]
                value_at(new, c) == if c == object() {
                    v
                } else {
                    value_at(row, c)
                } by {
                assert(value_at(new, c) == then_holds(row, set, seq![v], None, none, c));
                reveal_with_fuel(last_of, 3);
                assert(set.drop_last() =~= Seq::empty());
            }
            assert forall|c: Text| c != object() implies value_at(new, c) == #[trigger] value_at(
                row,
                c,
            ) by {}
            lemma_own_row(g, s, row, new);
            let x = event_of(g, s.query, s.cols, row);
            let y = event_of(g, s.query, s.cols, new);
            assert(x(from) == y(from));
            assert(field(asked(g, s.query, s.cols, new), from) == field(
                asked(g, s.query, s.cols, row),
                from,
            ));
            assert(value_at(new, object()) == v);
            assert(does(g, x, x));
        }
        assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
            #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
            has_plans(w, names) && fit(ground(w), s, a) && fit(ground(w), s, b) && is_behind(
                a,
                x,
                of,
                values(asked(ground(w), s.query, s.cols, a)),
                None,
                none,
            ) && is_behind(
                b,
                y,
                of,
                values(asked(ground(w), s.query, s.cols, b)),
                None,
                none,
            ) implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
            let env = ground(w).env;
            let ways = Seq::<super::ways::Way>::empty();
            assert(super::ways::all_values(env, ways, x) =~= super::ways::all_values(env, ways, a));
            assert(super::ways::all_values(env, ways, y) =~= super::ways::all_values(env, ways, b));
        }
    }
    lemma_mapped(j, input, of, None, none, names, s, t, may, values, does);
}

/// The same of any flow whose rows fit `s`: the module's column is gone, and nothing else.
pub(in crate::cql) proof fn lemma_own_gone(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    t: Shape,
    s: Shape,
    may: May,
)
    requires
        flows(input, names, t, may),
        t.query == s.query,
        t.cols == s.cols,
        t.by == s.by,
        forall|g: Ground, row: Record| #[trigger] fit(g, t, row) ==> fit(g, s, row),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(
                p,
                input,
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ),
    ensures
        flows(j, names, s, behind(may, each_by(unchanged()))),
{
    let of = Seq::<(String, Term)>::empty();
    let drop = seq![object()];
    let values: spec_fn(Asked) -> Seq<Value> = |q: Asked| Seq::<Value>::empty();
    let does = unchanged();
    lemma_object_own();
    assert(super::maps::does_as(t, s, of, None, drop, names, values, does)) by {
        assert forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), t, row), fit(ground(w), s, new)]
            has_plans(w, names) && fit(ground(w), t, row) && is_behind(
                row,
                new,
                of,
                values(asked(ground(w), t.query, t.cols, row)),
                None,
                drop,
            ) implies fit(ground(w), s, new) && changes(
            ground(w),
            does,
            event_of(ground(w), t.query, t.cols, row),
            event_of(ground(w), s.query, s.cols, new),
        ) by {
            let g = ground(w);
            let set = of.map_values(|one: (String, Term)| one.0@);
            assert(set =~= Seq::<Text>::empty());
            assert forall|c: Text| c != object() implies value_at(new, c) == #[trigger] value_at(
                row,
                c,
            ) by {
                assert(value_at(new, c) == then_holds(
                    row,
                    set,
                    Seq::<Value>::empty(),
                    None,
                    drop,
                    c,
                ));
                reveal_with_fuel(last_of, 2);
                assert(!drop.contains(c)) by {
                    if drop.contains(c) {
                        let i = choose|i: int| 0 <= i < drop.len() && drop[i] == c;
                    }
                }
            }
            assert(fit(g, t, row));
            assert(fit(g, s, row));
            lemma_own_row(g, s, row, new);
            let x = event_of(g, s.query, s.cols, row);
            assert(does(g, x, x));
        }
        assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
            #![trigger has_plans(w, names), (s.by)(ground(w), x, y), (t.by)(ground(w), a, b)]
            has_plans(w, names) && fit(ground(w), t, a) && fit(ground(w), t, b) && is_behind(
                a,
                x,
                of,
                values(asked(ground(w), t.query, t.cols, a)),
                None,
                drop,
            ) && is_behind(
                b,
                y,
                of,
                values(asked(ground(w), t.query, t.cols, b)),
                None,
                drop,
            ) implies (s.by)(ground(w), x, y) == (t.by)(ground(w), a, b) by {
            let env = ground(w).env;
            let ways = Seq::<super::ways::Way>::empty();
            assert(super::ways::all_values(env, ways, x) =~= super::ways::all_values(env, ways, a));
            assert(super::ways::all_values(env, ways, y) =~= super::ways::all_values(env, ways, b));
        }
    }
    lemma_mapped(j, input, of, None, drop, names, t, s, may, values, does);
}

/// A `map` that takes the module's column away keeps the events, and their order.
pub(in crate::cql) proof fn lemma_object_gone(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    from: Text,
    vee: Held,
)
    requires
        flows(input, names, marked(s, from, vee), may),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(
                p,
                input,
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ),
    ensures
        flows(j, names, s, behind(may, each_by(unchanged()))),
{
    lemma_own_gone(j, input, names, marked(s, from, vee), s, may);
}

/// A value whose text reads as an object or an array that `parseJson()` takes.
pub open spec fn an_object(v: Value) -> bool {
    there(v) && (read_json(text_of(v)) matches Some(j) && parses(j) && (j is Object || j is List)
        && !nameless(j))
}

/// An event is kept as it was in every name outside the prefix, or may be dropped.
proof fn lemma_event_allowed(
    g: Ground,
    x: Event,
    from: Text,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    named: spec_fn(Text) -> bool,
    kept: bool,
)
    requires
        forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> !under(prefix, name),
        !kept ==> !an_object(x(from)),
    ensures
        ({
            let gives = json_gives(from, prefix, nulls, exclude_empty, false);
            if kept {
                allows_alike(gives, |g: Ground, x: Event| x, named, g, x)
            } else {
                gives(g, x, None)
            }
        }),
{
    reveal(allows_alike);
    let gives = json_gives(from, prefix, nulls, exclude_empty, false);
    let v = x(from);
    let s = text_of(v);
    lemma_read_written(s, g.env);
    if !there(v) {
        assert(gives(g, x, Some(x)));
        assert(gives(g, x, None));
    } else {
        match read_json(s) {
            Some(j) => if parses(j) && (j is Object || j is List) && !nameless(j) {
                let leaves = json_leaves(j, Seq::empty());
                let written = |one: (Text, Json)|
                    written_of(one.1, g.env, said_number(g.env, v, prefix, prefix + one.0));
                let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
                let y = json_event(x, leaves, values, prefix, nulls, exclude_empty, false);
                lemma_made_open(x, j, values, prefix, nulls, exclude_empty, false);
                assert(super::super::stages::parsed::leaves_written(
                    g.env,
                    y,
                    x,
                    v,
                    j,
                    values,
                    prefix,
                    nulls,
                    exclude_empty,
                    false,
                ));
                assert(Some(y)->Some_0 == y);
                assert(read_json(text_of(x(from)))->Some_0 == j);
                assert(gives(g, x, Some(y)));
                assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies y(name)
                    == x(name) by {
                    lemma_json_outside(x, j, prefix, nulls, exclude_empty, false, written, name);
                }
            } else {
                assert(gives(g, x, Some(x)));
                assert(gives(g, x, None));
            },
            None => {
                assert(gives(g, x, Some(x)));
                assert(gives(g, x, None));
            },
        }
    }
}

/// The three nodes are `parseJson()` as far as the names outside the prefix go.
pub proof fn lemma_json_nodes(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    from: Text,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    named: spec_fn(Text) -> bool,
    said: spec_fn(Asked) -> bool,
)
    requires
        from.len() > 0,
        closed(may),
        forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> !under(prefix, name),
        // Where what is no JSON drops, no event with an object does.
        forall|q: Asked| #[trigger] an_object(field(q, from)) ==> said(q),
        flows(
            j,
            names,
            s,
            behind(
                behind(
                    behind(may, each_by(unchanged())),
                    super::super::stages::read::filters::passing(s.query, s.cols, said),
                ),
                each_by(unchanged()),
            ),
        ),
    ensures
        flows(
            j,
            names,
            s,
            behind(
                may,
                on_named(
                    each_zero_or_one(json_gives(from, prefix, nulls, exclude_empty, false)),
                    named,
                ),
            ),
        ),
{
    let same = |g: Ground, x: Event| x;
    let gives = json_gives(from, prefix, nulls, exclude_empty, false);
    assert(super::fills::made_by(same) =~= unchanged());
    assert(behind(may, each_by(unchanged())) =~= may) by {
        assert forall|g: Ground, after: super::super::stages::Events| #[trigger]
            behind(may, each_by(unchanged()))(g, after) == may(g, after) by {
            if behind(may, each_by(unchanged()))(g, after) {
                let (before, made) = choose|
                    before: super::super::stages::Events,
                    made: super::super::stages::Events,
                | #[trigger]
                    may(g, before) && #[trigger] each_by(unchanged())(g, before, made) && all_alike(
                        made,
                        after,
                    );
                assert(made =~= before) by {
                    assert forall|i: int| 0 <= i < made.len() implies made[i] == before[i] by {
                        assert(unchanged()(g, before[i], made[i]));
                    }
                }
            }
            if may(g, after) {
                assert(each_by(unchanged())(g, after, after));
                assert(all_alike(after, after));
            }
        }
    }
    assert forall|g: Ground, x: Event|
        #![trigger super::super::stages::read::filters::genuine(g, s.query, s.cols, x)]
        super::super::stages::read::filters::genuine(g, s.query, s.cols, x) implies if said(
        asked(g, s.query, s.cols, super::super::stages::read::filters::row_of(x)),
    ) {
        allows_alike(gives, same, named, g, x)
    } else {
        gives(g, x, None)
    } by {
        let q = asked(g, s.query, s.cols, super::super::stages::read::filters::row_of(x));
        assert(x(from) == field(q, from));
        let kept = said(q);
        if !kept {
            assert(!an_object(field(q, from)));
        }
        lemma_event_allowed(g, x, from, prefix, nulls, exclude_empty, named, kept);
    }
    lemma_filtered_named(j, names, s, may, s.query, s.cols, said, same, gives, named);
}

} // verus!
