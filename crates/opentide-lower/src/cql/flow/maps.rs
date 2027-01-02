//! A `map` node of any size: the columns it sets, those it keeps and those it drops,
//! and what a flow is behind it.
//!
//! What a stage makes of an event is said of a row by what stands in its columns, so
//! nothing here depends on how a record is written.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_left, lemma_listed, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{names_it, staying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, place, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_map_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans, lemma_node};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- The node
/// Whether a plan is a `map` that sets these columns, keeps only those named, where
/// some are, and drops some.
pub open spec fn says_map(
    p: means::Plan,
    input: formal::Json,
    of: Seq<(String, Term)>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
) -> bool {
    p matches means::Plan::Map { input: q, set, keep: stay, drop: go } && {
        &&& says_plan(input, *q)
        &&& set.len() == of.len()
        &&& forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i].0@ && says_term(
                of[i].1.formal(),
                set[i].1,
            )
        &&& match keep {
            Some(names) => stay == Some(means::Naming { names, like: Seq::empty() }),
            None => stay is None,
        }
        &&& go == means::Naming { names: drop, like: Seq::empty() }
    }
}

/// The names in a list of texts, where each is one.
proof fn lemma_names(of: Seq<String>)
    ensures
        form::names(each(of)) matches Some(names) ==> names == of.map_values(|n: String| n@),
{
    if let Some(names) = form::names(each(of)) {
        assert forall|i: int| 0 <= i < of.len() implies names[i] == #[trigger] of[i]@ by {
            assert(each(of)->List_0[i] == of[i].formal());
        }
        assert(names =~= of.map_values(|n: String| n@));
    }
}

/// What a `map` of new columns alone is read as.
pub proof fn lemma_sets(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of))]),
        says_plan(j, p),
    ensures
        says_map(p, input, of, None, Seq::empty()),
{
    lemma_words();
    let members = seq![("input"@, input), ("set"@, each_pair(of))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    lemma_map_says(j, p);
    lemma_the_pairs(of, p);
    assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
}

/// The same of one that says which columns stay.
pub proof fn lemma_projects(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    keep: Seq<String>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of)), ("keep"@, each(keep))]),
        says_plan(j, p),
    ensures
        says_map(p, input, of, Some(keep.map_values(|n: String| n@)), Seq::empty()),
{
    lemma_words();
    let members = seq![("input"@, input), ("set"@, each_pair(of)), ("keep"@, each(keep))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "keep"@);
    lemma_map_says(j, p);
    lemma_the_pairs(of, p);
    lemma_names(keep);
    assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
    assert((p->Map_keep->0).like =~= Seq::empty());
}

/// And of one that says which go beside those that it sets.
pub proof fn lemma_replaces(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    drop: Seq<String>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of)), ("drop"@, each(drop))]),
        says_plan(j, p),
    ensures
        says_map(p, input, of, None, drop.map_values(|n: String| n@)),
{
    lemma_words();
    let members = seq![("input"@, input), ("set"@, each_pair(of)), ("drop"@, each(drop))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "drop"@);
    lemma_map_says(j, p);
    lemma_the_pairs(of, p);
    lemma_names(drop);
    assert(p->Map_drop.like =~= Seq::empty());
}

/// And of one that only says which go.
pub proof fn lemma_drops(j: formal::Json, input: formal::Json, drop: Seq<String>, p: means::Plan)
    requires
        is_node(
            j,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop))],
        ),
        says_plan(j, p),
    ensures
        says_map(p, input, Seq::empty(), None, drop.map_values(|n: String| n@)),
{
    lemma_words();
    let of = Seq::<(String, Term)>::empty();
    let members = seq![("input"@, input), ("set"@, each_pair(of)), ("drop"@, each(drop))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "drop"@);
    lemma_map_says(j, p);
    lemma_the_pairs(of, p);
    lemma_names(drop);
    assert(p->Map_drop.like =~= Seq::empty());
}

proof fn lemma_the_pairs(of: Seq<(String, Term)>, p: means::Plan)
    requires
        p matches means::Plan::Map { set, .. } && crate::made::nodes::pairs_say(each_pair(of), set),
    ensures
        p matches means::Plan::Map { set, .. } && set.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i].0@ && says_term(
                of[i].1.formal(),
                set[i].1,
            ),
{
    let set = p->Map_set;
    assert(each_pair(of)->List_0.len() == of.len());
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] set[i]).0 == of[i].0@ && says_term(
        of[i].1.formal(),
        set[i].1,
    ) by {
        assert(each_pair(of)->List_0[i] == crate::made::pair(of[i]));
    }
}

/// The words of a `map` are seven.
proof fn lemma_words()
    ensures
        "input"@ != "node"@,
        "set"@ != "node"@,
        "input"@ != "set"@,
        "keep"@ != "node"@,
        "keep"@ != "input"@,
        "keep"@ != "set"@,
        "keep_like"@ != "node"@,
        "keep_like"@ != "input"@,
        "keep_like"@ != "set"@,
        "keep_like"@ != "keep"@,
        "drop"@ != "node"@,
        "drop"@ != "input"@,
        "drop"@ != "set"@,
        "drop"@ != "keep"@,
        "drop"@ != "keep_like"@,
        "drop_like"@ != "node"@,
        "drop_like"@ != "input"@,
        "drop_like"@ != "set"@,
        "drop_like"@ != "keep"@,
        "drop_like"@ != "drop"@,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
}

// ---- What a row holds behind it
/// The place of the last of some names that is this one, or -1.
pub open spec fn last_of(names: Seq<Text>, c: Text) -> int
    decreases names.len(),
{
    if names.len() == 0 {
        -1
    } else if names.last() == c {
        names.len() - 1
    } else {
        last_of(names.drop_last(), c)
    }
}

/// What stands in a column behind a `map` that set some columns to some values.
pub open spec fn then_holds(
    row: Record,
    set: Seq<Text>,
    values: Seq<Value>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    c: Text,
) -> Value {
    if last_of(set, c) >= 0 {
        values[last_of(set, c)]
    } else if !drop.contains(c) && (keep matches Some(names) ==> names.contains(c)) {
        value_at(row, c)
    } else {
        Value::Missing
    }
}

/// A list of columns holds the last value given to a name.
pub(in crate::cql) proof fn lemma_given(set: Seq<Text>, values: Seq<Value>, c: Text)
    requires
        set.len() == values.len(),
    ensures
        ({
            let given = Seq::new(set.len(), |k: int| (set[k], values[k]));
            &&& holds(given, c) == (last_of(set, c) >= 0)
            &&& last_of(set, c) >= 0 ==> value_at(given, c) == values[last_of(set, c)]
            &&& -1 <= last_of(set, c) < set.len()
        }),
    decreases set.len(),
{
    let given = Seq::new(set.len(), |k: int| (set[k], values[k]));
    if set.len() > 0 {
        lemma_given(set.drop_last(), values.drop_last(), c);
        let less = Seq::new(
            set.drop_last().len(),
            |k: int| (set.drop_last()[k], values.drop_last()[k]),
        );
        assert(given.drop_last() =~= less);
        assert(given.last() == (set.last(), values.last()));
        if set.last() != c {
            assert(place(given, c) == place(less, c));
            lemma_place(less, c);
            let i = last_of(set, c);
            assert(i == last_of(set.drop_last(), c));
            if i >= 0 {
                assert(less[place(less, c)] == given[place(given, c)]);
            }
        }
    } else {
        assert(given.len() == 0);
    }
}

/// What stands in each column of a row behind a `map`.
pub proof fn lemma_then_holds(
    row: Record,
    set: Seq<(Text, means::Term)>,
    of: Seq<Text>,
    values: Seq<Value>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    c: Text,
)
    requires
        set.len() == of.len() == values.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i],
    ensures
        ({
            let stay = match keep {
                Some(names) => Some(means::Naming { names, like: Seq::empty() }),
                None => None,
            };
            let go = means::Naming { names: drop, like: Seq::empty() };
            value_at(set_on(row, set, stay, go, values), c) == then_holds(
                row,
                of,
                values,
                keep,
                drop,
                c,
            )
        }),
{
    let stay = match keep {
        Some(names) => Some(means::Naming { names, like: Seq::empty() }),
        None => None,
    };
    let go = means::Naming { names: drop, like: Seq::empty() };
    let given = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    assert(given =~= Seq::new(of.len(), |k: int| (of[k], values[k])));
    lemma_given(of, values, c);
    lemma_over(staying(row, stay, go), given, c);
    let stays = |c: (Text, Value)|
        !names_it(go, c.0) && match stay {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(row, stay, go) == row.filter(stays));
    lemma_left(row, stays, c);
}

// ---- The flow behind it
/// A row behind a `map`, as far as its columns tell.
pub open spec fn is_behind(
    row: Record,
    new: Record,
    of: Seq<(String, Term)>,
    values: Seq<Value>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
) -> bool {
    forall|c: Text| #[trigger]
        value_at(new, c) == then_holds(
            row,
            of.map_values(|one: (String, Term)| one.0@),
            values,
            keep,
            drop,
            c,
        )
}

/// What a stage has to say of each row for a `map` to be that stage: that its events
/// are what the stage makes of those before, and stand to each other as they did.
pub open spec fn does_as(
    s: Shape,
    t: Shape,
    of: Seq<(String, Term)>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    names: Names,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    &&& forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
        has_plans(w, names) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            keep,
            drop,
        ) ==> fit(ground(w), t, new) && changes(
            ground(w),
            does,
            event_of(ground(w), s.query, s.cols, row),
            event_of(ground(w), t.query, t.cols, new),
        )
    &&& forall|w: World, a: Record, b: Record, x: Record, y: Record|
        #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
        {
            &&& has_plans(w, names)
            &&& fit(ground(w), s, a)
            &&& fit(ground(w), s, b)
            &&& is_behind(a, x, of, values(asked(ground(w), s.query, s.cols, a)), keep, drop)
            &&& is_behind(b, y, of, values(asked(ground(w), s.query, s.cols, b)), keep, drop)
        } ==> (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b)
}

/// A `map` whose terms have the values that the stage gives them is that stage.
pub proof fn lemma_mapped(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        flows(input, names, s, may),
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_map(p, input, of, keep, drop),
        forall|q: Asked| (#[trigger] values(q)).len() == of.len(),
        forall|k: int|
            0 <= k < of.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                super::fields::nth(values, k),
            ),
        does_as(s, t, of, keep, drop, names, values, does),
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let of_row = |g: Ground, row: Record| values(asked(g, s.query, s.cols, row));
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies maps_by(
        w,
        p,
        input,
        s,
        t,
        does,
        of_row,
    ) by {
        let g = ground(w);
        assert(says_map(p, input, of, keep, drop));
        if let means::Plan::Map { input: q, set, keep: stay, drop: go } = p {
            assert forall|here: Scope, k: int|
                fit(g, s, here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                of_row(g, here.row)[k],
            ) by {
                let is = super::fields::nth(values, k);
                assert(worth_there(names, s.query, s.cols, of[k].1, is));
                assert(worth(w, of[k].1, here, is(asked(g, s.query, s.cols, here.row))));
                assert(says_term(of[k].1.formal(), set[k].1));
            }
            let to = |row: Record| set_on(row, set, stay, go, of_row(g, row));
            let columns = of.map_values(|one: (String, Term)| one.0@);
            assert forall|row: Record| #[trigger] fit(g, s, row) implies is_behind(
                row,
                to(row),
                of,
                of_row(g, row),
                keep,
                drop,
            ) by {
                assert forall|c: Text| #[trigger]
                    value_at(to(row), c) == then_holds(
                        row,
                        columns,
                        of_row(g, row),
                        keep,
                        drop,
                        c,
                    ) by {
                    lemma_then_holds(row, set, columns, of_row(g, row), keep, drop, c);
                }
            }
            assert forall|row: Record| #[trigger] fit(g, s, row) implies fit(g, t, to(row))
                && changes(
                g,
                does,
                event_of(g, s.query, s.cols, row),
                event_of(g, t.query, t.cols, to(row)),
            ) by {
                let _ = fit(g, t, to(row));
            }
            assert forall|a: Record, b: Record| #[trigger]
                fit(g, s, a) && #[trigger] fit(g, s, b) implies (t.by)(g, to(a), to(b)) == (s.by)(
                g,
                a,
                b,
            ) by {}
        }
    }
    lemma_map_flows(j, input, names, s, t, may, does, of_row);
}

} // verus!
