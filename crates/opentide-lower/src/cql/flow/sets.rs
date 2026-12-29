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
use super::super::seen::one_string;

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
use crate::told::lemma_all_stay;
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
        settled(v) && one_string(v) && (number ==> numeral(v) || v is Missing)
    } by {
        lemma_field_settled(ground(w), query, cols, row, name);
        let q = asked(ground(w), query, cols, row);
        assert(settled(says(q)));
        assert(one_string(says(q)));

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
