//! A column set in each row, as the field of LogScale's that a stage writes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{constant, term_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{names_it, staying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_map_says};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, each_pair, lemma_read_term, says_function, says_plan, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::parts::lemma_all_stay;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans, lemma_node, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::assigned;
#[cfg(verus_keep_ghost)]
use super::columns::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A `map` that sets one column and leaves the others.
pub proof fn lemma_sets_one(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of))]),
        of.len() == 1,
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input: q, set, keep, drop } && {
            &&& says_plan(input, *q)
            &&& set.len() == 1
            &&& set[0].0 == of[0].0@
            &&& says_term(of[0].1.formal(), set[0].1)
            &&& keep is None
            &&& drop.names.len() == 0
            &&& drop.like.len() == 0
        },
{
    assert("input"@ != "node"@ && "set"@ != "node"@ && "input"@ != "set"@ && "keep"@ != "node"@
        && "keep"@ != "input"@ && "keep"@ != "set"@ && "keep_like"@ != "node"@ && "keep_like"@
        != "input"@ && "keep_like"@ != "set"@ && "drop"@ != "node"@ && "drop"@ != "input"@
        && "drop"@ != "set"@ && "drop_like"@ != "node"@ && "drop_like"@ != "input"@ && "drop_like"@
        != "set"@) by {
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("set");
        reveal_strlit("keep");
        reveal_strlit("keep_like");
        reveal_strlit("drop");
        reveal_strlit("drop_like");
    }
    let members = seq![("input"@, input), ("set"@, each_pair(of))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    lemma_map_says(j, p);
    assert(each_pair(of)->List_0[0] == crate::made::pair(of[0]));
}

/// Where no column goes, each stays.
pub proof fn lemma_stays(row: Record, keep: Option<means::Naming>, drop: means::Naming)
    requires
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, keep, drop) == row,
{
    let stays = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert forall|i: int| 0 <= i < row.len() implies stays(#[trigger] row[i]) by {
        assert(!drop.names.contains(row[i].0));
    }
    lemma_all_stay(row, stays);
}

/// A column that a `map` sets to a value, or to what it held where there is none, is
/// `field := value`.
pub proof fn lemma_assign_flows(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    may: May,
    name: Text,
    number: bool,
    value: Says,
)
    requires
        flows(input, names, s, may),
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of))]),
        of.len() == 1,
        of[0].0@ == column_of(name),
        can_set(s.cols, name),
        apart_from(s.by, column_of(name)),
        holds_field(names, s.query, s.cols, value, false),
        worth_there(names, s.query, s.cols, of[0].1, |q: Asked| or_else(value(q), field(q, name))),
        (exists|x: means::Term| #[trigger] says_term(of[0].1.formal(), x)) ==> holds_field(
            names,
            s.query,
            s.cols,
            |q: Asked| or_else(value(q), field(q, name)),
            number,
        ),
    ensures
        flows(
            j,
            names,
            Shape { cols: set_in(s.cols, name, number), ..s },
            behind(may, each_by(assigns(name, value))),
        ),
{
    let t = Shape { cols: set_in(s.cols, name, number), ..s };
    let does = assigns(name, value);
    let is = |q: Asked| or_else(value(q), field(q, name));
    let values = |g: Ground, row: Record| seq![is(asked(g, s.query, s.cols, row))];
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies maps_by(
        w,
        p,
        input,
        s,
        t,
        does,
        values,
    ) by {
        let g = ground(w);
        lemma_sets_one(j, input, of, p);
        if let means::Plan::Map { input: q, set, keep, drop } = p {
            assert forall|here: Scope, k: int|
                sound(g, s.query, s.cols, here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                values(g, here.row)[k],
            ) by {
                assert(worth(w, of[0].1, here, is(asked(g, s.query, s.cols, here.row))));
            }
            let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
            assert forall|row: Record| #[trigger] sound(g, s.query, s.cols, row) implies {
                &&& to(row) == with_column(row, name, is(asked(g, s.query, s.cols, row)))
                &&& sound(g, t.query, t.cols, to(row))
                &&& changes(
                    g,
                    does,
                    event_of(g, s.query, s.cols, row),
                    event_of(g, t.query, t.cols, to(row)),
                )
            } by {
                let here = asked(g, s.query, s.cols, row);
                let v = is(here);
                assert(Seq::new(set.len(), |k: int| (set[k].0, values(g, row)[k])) =~= seq![
                    (column_of(name), v),
                ]);
                lemma_stays(row, keep, drop);
                lemma_set(g, s.query, s.cols, row, name, number, v);
                let (before, after) = (
                    event_of(g, s.query, s.cols, row),
                    event_of(g, t.query, t.cols, to(row)),
                );
                let made = assigned(before, name, value(here));
                assert(is_row(g, here, before));
                assert(does(g, before, made));
                assert(alike(made, after)) by {
                    assert(alike(after, super::super::stages::set(before, name, v)));
                }
            }
            assert forall|a: Record, b: Record| #[trigger]
                sound(g, s.query, s.cols, a) && #[trigger] sound(g, s.query, s.cols, b) implies (
            t.by)(g, to(a), to(b)) == (s.by)(g, a, b) by {}
        }
    }
    lemma_map_flows(j, input, names, s, t, may, does, values);
}

/// A constant that is not `null` is there.
pub proof fn lemma_a_constant(j: formal::Json, x: means::Term)
    requires
        says_term(j, x),
        get(j, "field"@) is None,
        get(j, "const"@) matches Some(c) && (c is Str || c is Bool || c is Real || (
        c matches formal::Json::Int(n) && opentide_semantics::text::fits(n))),
    ensures
        x matches means::Term::Const(v) && !(v is Missing),
{
    reveal_strlit("field");
    reveal_strlit("const");
    let deep = lemma_read_term(j, x);
    reveal(crate::made::says_term);
    reveal(term_form);
    reveal(constant);
}

/// A constant that is there needs nothing to stand in for it.
pub proof fn lemma_there_stays(
    names: Names,
    query: Text,
    cols: Layout,
    value: Term,
    says: Says,
    name: Text,
)
    requires
        worth_there(names, query, cols, value, says),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> (x matches means::Term::Const(v) && !(v is Missing)),
    ensures
        worth_there(names, query, cols, value, |q: Asked| or_else(says(q), field(q, name))),
{
    let is = |q: Asked| or_else(says(q), field(q, name));
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, value, here, is(asked(ground(w), query, cols, here.row))) by {
        let v = says(asked(ground(w), query, cols, here.row));
        assert(worth(w, value, here, v));
        assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
            w,
            x,
            here,
            or_else(v, field(asked(ground(w), query, cols, here.row), name)),
        ) by {
            assert(gives(w, x, here, v));
            lemma_plain_gives(w, x, here, x->Const_0);
            reveal(gives);
            assert(crate::told::alike(here, here));
        }
    }
}

/// `coalesce` of a value and the field it is written to.
pub proof fn lemma_either(
    names: Names,
    query: Text,
    cols: Layout,
    r: Term,
    value: Term,
    old: Term,
    says: Says,
    name: Text,
)
    requires
        worth_there(names, query, cols, value, says),
        worth_there(names, query, cols, old, |q: Asked| field(q, name)),
        r.formal() == call_json("coalesce"@, each(seq![value, old])),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![value, old]),
                xs,
            ) && says_function(call_json("coalesce"@, each(seq![value, old])), f)),
    ensures
        worth_there(names, query, cols, r, |q: Asked| or_else(says(q), field(q, name))),
{
    let is = |q: Asked| or_else(says(q), field(q, name));
    let was = |q: Asked| field(q, name);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, r, here, is(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(worth(w, value, here, says(q)));
        assert(worth(w, old, here, was(q)));
        lemma_first_there(w, r, value, old, here, says(q), field(q, name));
    }
}

/// A term that says only what another does has its value.
pub proof fn lemma_as_worth(names: Names, query: Text, cols: Layout, r: Term, of: Term, says: Says)
    requires
        worth_there(names, query, cols, of, says),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
    ensures
        worth_there(names, query, cols, r, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, r, here, says(asked(ground(w), query, cols, here.row))) by {
        assert(worth(w, of, here, says(asked(ground(w), query, cols, here.row))));
    }
}

/// A plan that says only what another does gives the same events.
pub proof fn lemma_as_flows(r: formal::Json, of: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(of, names, s, may),
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> says_plan(of, p),
    ensures
        flows(r, names, s, may),
{
    reveal(table_of);
}

/// What a field holds where a value is none is what a field may hold: a number where
/// both are, or where the value is there.
pub proof fn lemma_or_else(
    names: Names,
    query: Text,
    cols: Layout,
    value: Term,
    says: Says,
    name: Text,
    number: bool,
    constant: bool,
)
    requires
        name.len() > 0,
        holds_field(names, query, cols, says, number),
        worth_there(names, query, cols, value, says),
        constant ==> forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> (x matches means::Term::Const(v) && !(v is Missing)),
        number && !constant ==> forall|q: Asked| q.cols == cols ==> #[trigger] is_number(q, name),
        constant ==> exists|x: means::Term| #[trigger] says_term(value.formal(), x),
    ensures
        holds_field(names, query, cols, |q: Asked| or_else(says(q), field(q, name)), number),
{
    let is = |q: Asked| or_else(says(q), field(q, name));
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = is(asked(ground(w), query, cols, row));
        settled(v) && (number ==> numeral(v) || v is Missing)
    } by {
        lemma_field_settled(ground(w), query, cols, row, name);
        let q = asked(ground(w), query, cols, row);
        assert(settled(says(q)));
        if constant {
            let x = choose|x: means::Term| #[trigger] says_term(value.formal(), x);
            let site = opentide_semantics::env::Site {
                run: opentide_semantics::env::RunId::Nth(0),
                way: Seq::empty(),
            };
            let here = Scope { row, ..Scope::empty(site) };
            assert(sound(ground(w), query, cols, here.row));
            assert(worth(w, value, here, says(q)));
            lemma_plain_gives(w, x, here, x->Const_0);
            assert(gives(w, x, here, says(q)));
            reveal(gives);
            assert(crate::told::alike(here, here));
        } else if number {
            assert(is_number(q, name));
        }
    }
}

/// A value, or another where there is none.
pub open spec fn or_else(v: Value, u: Value) -> Value {
    if v is Missing {
        u
    } else {
        v
    }
}

} // verus!
