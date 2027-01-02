//! The rows of several parts under one set of columns: the inputs of a `FROM` with
//! subqueries, and the branches of a `FORK`.
//!
//! Verus: proved in #5242
//!
//! Proved: the columns are those that [`unites`](super::stages::unites) says, and each plan
//! moves the columns of its part there ([`unions`]). What the rows of such a union are is in
//! `homed_proof`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env as Answers, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column as cell_of, one};

use super::coded::same_ty;
use super::columns::in_order;
#[cfg(verus_keep_ghost)]
use super::columns_proof::texts_in;
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::expr::open_name;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, known_of, named_type, said_single};
#[cfg(verus_keep_ghost)]
use super::lists_proof::lemma_open_worth;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::stages::{
    all_typed, is_named, may_have, part_single, part_type, two_types, type_unsaid, union_typed,
};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Plan, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, says_term, term_opens};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_plain_gives, second, worth};

verus! {

/// The columns of each of some parts.
pub(super) open spec fn cols_each(inputs: Seq<(Plan, Env)>) -> Seq<meaning::Columns> {
    inputs.map_values(|i: (Plan, Env)| cols_of(i.1))
}

/// The plan of each of some parts.
pub(super) open spec fn plans_each(inputs: Seq<(Plan, Env)>) -> Seq<Plan> {
    inputs.map_values(|i: (Plan, Env)| i.0)
}

/// Whether each part may have a column of a name, and the module has it in one place of them all.
pub(super) open spec fn stored_by_all(
    parts: Seq<meaning::Columns>,
    name: Text,
    place: Text,
) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> may_have(#[trigger] parts[i], name) && meaning::stored(
            parts[i],
            name,
        ) == place
}

/// Whether a column stands for those of one name in the parts.
pub(super) open spec fn column_joins(
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
    c: meaning::Column,
) -> bool {
    &&& union_typed(parts, nulls, name, c.ty)
    &&& c.single ==> forall|i: int|
        0 <= i < parts.len() && may_have(#[trigger] parts[i], name) ==> part_single(parts[i], name)
    &&& c.stored == doubled(name) || stored_by_all(parts, name, c.stored)
}

/// Whether these are the columns that the parts have under one name each.
pub(super) open spec fn joins_columns(
    parts: Seq<meaning::Columns>,
    nulls: bool,
    of: meaning::Columns,
) -> bool {
    &&& !of.clock
    &&& of.open == exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).open
    &&& of.ecs == (of.open && forall|i: int|
        0 <= i < parts.len() && (#[trigger] parts[i]).open ==> parts[i].ecs)
    &&& forall|name: Text| #[trigger]
        of.known.contains_key(name) == exists|i: int|
            0 <= i < parts.len() && is_named(#[trigger] parts[i], name)
    &&& forall|name: Text| #[trigger]
        of.known.contains_key(name) ==> column_joins(parts, nulls, name, of.known[name])
}

/// Whether one part says a type of a column and another says none.
pub(super) open spec fn half_said(parts: Seq<meaning::Columns>, name: Text) -> bool {
    &&& exists|i: int|
        0 <= i < parts.len() && may_have(#[trigger] parts[i], name) && part_type(parts[i], name) is Unknown
    &&& exists|i: int|
        0 <= i < parts.len() && may_have(#[trigger] parts[i], name) && !(part_type(
            parts[i],
            name,
        ) is Unknown)
}

/// Whether a name is one of the metadata, which no mapping has.
pub(super) uninterp spec fn metadata_field(name: Text) -> bool;

/// Whether only the mapping says whether two parts give a column one type.
pub(super) open spec fn is_undecided(parts: Seq<meaning::Columns>, nulls: bool, name: Text) -> bool {
    nulls && !two_types(parts, name) && half_said(parts, name) && !metadata_field(name)
}

/// Whether a column of a union is null, as the query says or as the engine answers.
pub(super) open spec fn is_nulled(
    parts: Seq<meaning::Columns>,
    nulls: bool,
    e: Answers,
    name: Text,
) -> bool {
    nulls && two_types(parts, name) || is_undecided(parts, nulls, name) && second(
        e,
        open_name("union"@, Some(name)),
    )
}

/// Whether a term is what a part's row has of a column of the union.
pub(super) open spec fn gives_home(
    term: Term,
    of: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
) -> bool {
    &&& may_have(of, name) || nulls && two_types(parts, name)
    &&& forall|w: World, at: Scope| #[trigger]
        worth(
            w,
            term,
            at,
            if is_nulled(parts, nulls, w.env, name) {
                Value::Missing
            } else {
                one(cell_of(Value::Map(at.row), meaning::stored(of, name)))
            },
        )
}

/// Whether a column of the union is already where a part has it, or the part has none.
pub(super) open spec fn rests(
    of: meaning::Columns,
    all: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
) -> bool {
    &&& !(nulls && two_types(parts, name))
    &&& may_have(of, name) ==> !is_undecided(parts, nulls, name) && meaning::stored(of, name)
        == meaning::stored(all, name)
}

/// Whether a column of the union is one that is set.
pub(super) open spec fn is_set(set: Seq<(String, Term)>, place: Text) -> bool {
    exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == place
}

/// Whether each column that is set is one of the union, with what a part's row has of it.
pub(super) open spec fn all_set_home(
    set: Seq<(String, Term)>,
    of: meaning::Columns,
    all: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
) -> bool {
    forall|k: int|
        0 <= k < set.len() ==> exists|name: Text| #[trigger]
            all.known.contains_key(name) && (#[trigger] set[k]).0@ == meaning::stored(all, name)
                && gives_home(set[k].1, of, parts, nulls, name)
}

/// Whether what is set puts each column of a part where the union has it.
pub(super) open spec fn sets_homes(
    set: Seq<(String, Term)>,
    of: meaning::Columns,
    all: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
) -> bool {
    &&& all_set_home(set, of, all, parts, nulls)
    &&& forall|name: Text| #[trigger]
        all.known.contains_key(name) ==> is_set(set, meaning::stored(all, name)) || rests(
            of,
            all,
            parts,
            nulls,
            name,
        )
}

/// Whether a plan is that of a part with its columns where the union has them.
pub(super) open spec fn moves_home(
    input: Json,
    node: Json,
    of: meaning::Columns,
    all: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
) -> bool {
    exists|set: Seq<(String, Term)>| #[trigger]
        sets_homes(set, of, all, parts, nulls) && if set.len() == 0 {
            node == input
        } else {
            is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))])
        }
}

/// The same of each part.
pub(super) open spec fn all_home(
    inputs: Seq<(Plan, Env)>,
    plans: Seq<Plan>,
    all: meaning::Columns,
    nulls: bool,
) -> bool {
    &&& plans.len() == inputs.len()
    &&& forall|i: int|
        0 <= i < inputs.len() ==> moves_home(
            plans_each(inputs)[i].formal(),
            (#[trigger] plans[i]).formal(),
            cols_each(inputs)[i],
            all,
            cols_each(inputs),
            nulls,
        )
}

/// Whether a plan is the union of some parts, each with its columns where `all` has them.
pub(super) open spec fn unions(
    inputs: Seq<(Plan, Env)>,
    all: meaning::Columns,
    nulls: bool,
    r: Json,
) -> bool {
    &&& joins_columns(cols_each(inputs), nulls, all)
    &&& exists|plans: Seq<Plan>| #[trigger]
        all_home(inputs, plans, all, nulls) && if inputs.len() == 1 {
            r == plans[0].formal()
        } else {
            is_node(r, "union"@, seq![("inputs"@, each(plans))])
        }
}

/// A name is known where a column of the list has it.
pub(super) proof fn lemma_known_at(list: Seq<(String, Column)>, name: Text)
    ensures
        known_of(list).contains_key(name) <==> exists|j: int|
            0 <= j < list.len() && (#[trigger] list[j]).0@ == name,
    decreases list.len(),
{
    if list.len() > 0 {
        let rest = list.drop_first();
        lemma_known_at(rest, name);
        if exists|j: int| 0 <= j < list.len() && (#[trigger] list[j]).0@ == name {
            let j = choose|j: int| 0 <= j < list.len() && (#[trigger] list[j]).0@ == name;
            if j > 0 {
                assert(rest[j - 1] == list[j]);
            }
        }
        if exists|j: int| 0 <= j < rest.len() && (#[trigger] rest[j]).0@ == name {
            let j = choose|j: int| 0 <= j < rest.len() && (#[trigger] rest[j]).0@ == name;
            assert(list[j + 1] == rest[j]);
        }
        assert(list[0].0@ == list.first().0@);
    }
}

} // verus!

/// Whether a part has a column of a name.
#[verus_spec(r =>
    ensures
        r == is_named(cols_of(*env), name@),
)]
fn knows(env: &Env, name: &str) -> bool {
    env.columns.get(name).is_some() || (env.clock && name == "@timestamp")
}

/// The names that the parts have, some of them several times.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] texts_in(r@).contains(name) <==> exists|i: int|
            0 <= i < inputs@.len() && is_named(#[trigger] cols_each(inputs@)[i], name),
)]
fn names_of(inputs: &[(Plan, Env)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> exists|k: int|
                0 <= k < i && is_named(#[trigger] cols_each(inputs@)[k], name),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof_decl! { let ghost before = names@; }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= env.columns.0@.len(),
                forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> texts_in(
                    before,
                ).contains(name) || exists|k: int|
                    0 <= k < j && (#[trigger] env.columns.0@[k]).0@ == name,
            decreases env.columns.0@.len() - j,
        ))]
        while j < env.columns.0.len() {
            proof_decl! { let ghost had = names@; }
            names.push(env.columns.0[j].0.clone());
            proof! {
                assert(names@.drop_last() =~= had);
                lemma_pushed(had, names@);
            }
            j += 1;
        }
        proof_decl! { let ghost listed = names@; }
        if env.clock {
            names.push("@timestamp".to_owned());
            proof! {
                assert(names@.drop_last() =~= listed);
                lemma_pushed(listed, names@);
            }
        }
        proof! {
            let all = cols_each(inputs@);
            assert(all[i as int] == cols_of(*env));
            assert forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> exists|k: int|
                0 <= k < i + 1 && is_named(#[trigger] all[k], name) by {
                lemma_known_at(env.columns.0@, name);
                if is_named(all[i as int], name) {
                    assert(texts_in(names@).contains(name));
                }
                if texts_in(before).contains(name) {
                    let k = choose|k: int| 0 <= k < i && is_named(#[trigger] all[k], name);
                    assert(0 <= k < i + 1 && is_named(all[k], name));
                }
            }
        }
        i += 1;
    }
    names
}

verus! {

/// One text more in a list.
proof fn lemma_pushed(before: Seq<String>, after: Seq<String>)
    requires
        after.len() == before.len() + 1,
        after.drop_last() == before,
    ensures
        forall|name: Text| #[trigger]
            texts_in(after).contains(name) <==> texts_in(before).contains(name) || name
                == after.last()@,
{
    assert(texts_in(after) =~= texts_in(before).push(after.last()@));
    assert forall|name: Text| #[trigger]
        texts_in(after).contains(name) <==> texts_in(before).contains(name) || name
            == after.last()@ by {
        if texts_in(before).contains(name) {
            let k = texts_in(before).index_of(name);
            assert(texts_in(after)[k] == name);
        }
        if texts_in(after).contains(name) {
            let k = texts_in(after).index_of(name);
            if k < before.len() {
                assert(texts_in(before)[k] == name);
            }
        }
        assert(texts_in(after)[before.len() as int] == after.last()@);
    }
}

} // verus!

/// Whether the parts give a column of a name one type.
#[verus_verify]
enum Types {
    /// As far as the query says, and a `FORK` of two types is refused.
    One,
    /// They don't, so the column is null.
    Two,
    /// One part says a type, and another has the field as its mapping says.
    Open(Unknown),
}

/// What an index has under a name of these is never a field of its mapping.
const METADATA: [&str; 10] = [
    "_id",
    "_index",
    "_version",
    "_source",
    "_score",
    "_ignored",
    "_index_mode",
    "_size",
    "_tier",
    "_tsid",
];

/// Whether `FROM … METADATA` gives a name. Nothing is said of which those are.
// unproved(library): vstd has no specification of `contains` on an array of texts
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == metadata_field(name@),
)]
fn is_metadata(name: &str) -> bool {
    METADATA.contains(&name)
}

/// Whether the parts give a column of a name two types, and whether one gives it a type and
/// another what the mapping says, or what this crate does not know. A part that has no such
/// column gives it none.
#[verus_spec(r =>
    ensures
        r.0 == two_types(cols_each(inputs@), name@),
        r.1 == (!r.0 && half_said(cols_each(inputs@), name@)),
)]
fn differ(inputs: &[(Plan, Env)], name: &str) -> (bool, bool) {
    let mut first: Option<Ty> = None;
    let (mut two, mut unsaid) = (false, false);
    proof_decl! { let ghost all = cols_each(inputs@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            all == cols_each(inputs@),
            match first {
                Some(t) => !(t is Unknown) && exists|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                    && part_type(all[k], name@) == t,
                None => forall|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                    ==> part_type(all[k], name@) is Unknown,
            },
            unsaid == exists|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                && part_type(all[k], name@) is Unknown,
            two ==> two_types(all, name@),
            !two ==> forall|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                ==> part_type(all[k], name@) is Unknown || first == Some(part_type(all[k], name@)),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! { assert(all[i as int] == cols_of(*env)); }
        if knows(env, name) || env.open {
            let ty = env.column(name).ty;
            proof! { assert(ty == part_type(all[i as int], name@)); }
            if same_ty(ty, Ty::Unknown) {
                unsaid = true;
            } else if let Some(before) = first {
                proof! {
                    if ty != before {
                        let k = choose|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                            && part_type(all[k], name@) == before;
                        assert(0 <= k < i < all.len() && may_have(all[k], name@) && may_have(all[i as int], name@));
                        assert(two_types(all, name@));
                    }
                }
                two = two || !same_ty(ty, before);
            } else {
                first = Some(ty);
            }
        }
        i += 1;
    }
    (two, unsaid && first.is_some() && !two)
}

/// The column that stands for those of one name in the parts. Where a part has it under
/// another name in the module, or has none, it is stored under its own; and where the parts
/// that may have it differ in the type, no type is said. Two types that the query says make
/// it null, but in a `FORK`, which refuses them.
#[verus_spec(r =>
    ensures
        (exists|i: int| 0 <= i < inputs@.len() && is_named(#[trigger] cols_each(inputs@)[i], name@))
            ==> r is Some,
        r matches Some(c) ==> column_joins(
            cols_each(inputs@),
            !is_fork,
            name@,
            meaning::Column { stored: c.stored@, ty: c.ty, single: c.one },
        ),
)]
fn merged(inputs: &[(Plan, Env)], name: &str, is_fork: bool) -> Option<Column> {
    let mut found: Option<Column> = None;
    let (mut each, mut same, mut typed, mut one) = (true, true, true, true);
    proof_decl! { let ghost all = cols_each(inputs@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            all == cols_each(inputs@),
            each ==> forall|k: int| 0 <= k < i ==> may_have(#[trigger] all[k], name@),
            one ==> forall|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                ==> part_single(all[k], name@),
            match found {
                Some(f) => {
                    &&& same ==> forall|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                        ==> meaning::stored(all[k], name@) == f.stored@
                    &&& typed ==> forall|k: int| 0 <= k < i && may_have(#[trigger] all[k], name@)
                        ==> part_type(all[k], name@) == f.ty
                    &&& exists|a: int| 0 <= a < i && may_have(#[trigger] all[a], name@)
                        && part_type(all[a], name@) == f.ty
                    &&& !typed ==> exists|b: int| 0 <= b < i && may_have(#[trigger] all[b], name@)
                        && part_type(all[b], name@) != f.ty
                },
                None => forall|k: int| 0 <= k < i ==> !may_have(#[trigger] all[k], name@),
            },
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! { assert(all[i as int] == cols_of(*env)); }
        if knows(env, name) || env.open {
            let column = env.column(name);
            proof! {
                assert(column.ty == part_type(all[i as int], name@));
                assert(column.one == part_single(all[i as int], name@));
                assert(may_have(all[i as int], name@));
            }
            one = one && column.one;
            if let Some(first) = &found {
                same = same && column.stored.as_str() == first.stored.as_str();
                typed = typed && same_ty(column.ty, first.ty);
            } else {
                found = Some(column);
            }
        } else {
            each = false;
        }
        i += 1;
    }
    let first = found?;
    let own = stored(name);
    let same = same && (each || first.stored.as_str() == own.as_str());
    let is_null = !is_fork && differ(inputs, name).0;
    proof! {
        let ty = first.ty;
        let a = choose|a: int| 0 <= a < all.len() && may_have(#[trigger] all[a], name@)
            && part_type(all[a], name@) == ty;
        if !typed {
            let b = choose|b: int| 0 <= b < all.len() && may_have(#[trigger] all[b], name@)
                && part_type(all[b], name@) != ty;
            assert forall|of: Ty| !#[trigger] all_typed(all, name@, of) by {
                assert(may_have(all[a], name@) && may_have(all[b], name@));
            }
        } else {
            assert(all_typed(all, name@, ty));
        }
    }
    Some(Column {
        stored: if same { first.stored } else { own },
        ty: if is_null {
            Ty::Null
        } else if typed {
            first.ty
        } else {
            Ty::Unknown
        },
        one,
    })
}

verus! {

/// Whether this is what the types of the parts say of a column of a name.
spec fn type_said(parts: Seq<meaning::Columns>, nulls: bool, name: Text, of: Types) -> bool {
    match of {
        Types::One => !(nulls && two_types(parts, name)) && !is_undecided(parts, nulls, name),
        Types::Two => nulls && two_types(parts, name),
        Types::Open(why) => is_undecided(parts, nulls, name) && why.name() == open_name(
            "union"@,
            Some(name),
        ),
    }
}

/// The same of each column of a list.
spec fn types_say(
    parts: Seq<meaning::Columns>,
    nulls: bool,
    columns: Seq<(String, Column)>,
    types: Seq<Types>,
) -> bool {
    types.len() == columns.len() && forall|j: int|
        0 <= j < types.len() ==> type_said(parts, nulls, columns[j].0@, #[trigger] types[j])
}

/// A null is what the row has of a column of two types.
proof fn lemma_none_home(
    none: Term,
    of: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means::Term::Const(Value::Missing),
        nulls && two_types(parts, name),
    ensures
        gives_home(none, of, parts, nulls, name),
{
    assert forall|w: World, at: Scope| #[trigger] worth(w, none, at, Value::Missing) by {
        assert forall|x: means::Term| #[trigger]
            says_term(none.formal(), x) implies crate::told::gives(w, x, at, Value::Missing) by {
            lemma_plain_gives(w, x, at, Value::Missing);
        }
    }
}

/// A field is what the row has of a column that the mapping does not decide.
proof fn lemma_field_home(
    there: Term,
    of: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(there.formal(), x) ==> x == means::Term::Field(
                meaning::stored(of, name),
                None,
            ),
        may_have(of, name),
        !(nulls && two_types(parts, name)),
        !is_undecided(parts, nulls, name),
    ensures
        gives_home(there, of, parts, nulls, name),
{
    let place = meaning::stored(of, name);
    assert forall|w: World, at: Scope| #[trigger]
        worth(w, there, at, one(cell_of(Value::Map(at.row), place))) by {
        lemma_field_worth(w, there, at, place);
    }
}

/// A field is worth what the row has under its name.
proof fn lemma_field_worth(w: World, there: Term, at: Scope, place: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(there.formal(), x) ==> x == means::Term::Field(place, None),
    ensures
        worth(w, there, at, one(cell_of(Value::Map(at.row), place))),
{
    let v = one(cell_of(Value::Map(at.row), place));
    assert forall|x: means::Term| #[trigger] says_term(there.formal(), x) implies crate::told::gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_plain_gives(w, x, at, v);
    }
}

/// A term that is open between the two is, by the answer, one or the other.
proof fn lemma_open_home(
    either: Term,
    why: Unknown,
    there: Term,
    none: Term,
    of: meaning::Columns,
    parts: Seq<meaning::Columns>,
    nulls: bool,
    name: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(either.formal(), x) ==> (x matches means::Term::Open(o) && term_opens(
                o,
                why,
                there.formal(),
                none.formal(),
            )),
        forall|x: means::Term| #[trigger]
            says_term(there.formal(), x) ==> x == means::Term::Field(
                meaning::stored(of, name),
                None,
            ),
        forall|x: means::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means::Term::Const(Value::Missing),
        may_have(of, name),
        is_undecided(parts, nulls, name),
        why.name() == open_name("union"@, Some(name)),
    ensures
        gives_home(either, of, parts, nulls, name),
{
    let place = meaning::stored(of, name);
    assert forall|w: World, at: Scope| #[trigger]
        worth(
            w,
            either,
            at,
            if is_nulled(parts, nulls, w.env, name) {
                Value::Missing
            } else {
                one(cell_of(Value::Map(at.row), place))
            },
        ) by {
        let v = if is_nulled(parts, nulls, w.env, name) {
            Value::Missing
        } else {
            one(cell_of(Value::Map(at.row), place))
        };
        lemma_field_worth(w, there, at, place);
        assert(worth(w, none, at, Value::Missing)) by {
            assert forall|x: means::Term| #[trigger]
                says_term(none.formal(), x) implies crate::told::gives(
                w,
                x,
                at,
                Value::Missing,
            ) by {
                lemma_plain_gives(w, x, at, Value::Missing);
            }
        }
        lemma_open_worth(w, either, why, there, none, at, v);
    }
}

} // verus!

/// What a part has to set, so that each of its columns is where the union has it, and null
/// where the parts give it two types.
#[verus_spec(r =>
    with
        Ghost(parts): Ghost<Seq<meaning::Columns>>,
        Ghost(nulls): Ghost<bool>,
    requires
        types_say(parts, nulls, all.columns.0@, types@),
        !all.clock,
    ensures
        sets_homes(r@, cols_of(*of), cols_of(*all), parts, nulls),
)]
fn moved(of: &Env, all: &Env, types: &[Types]) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    proof_decl! { let ghost (a, u) = (cols_of(*of), cols_of(*all)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.columns.0@.len(),
            a == cols_of(*of),
            u == cols_of(*all),
            !all.clock,
            types_say(parts, nulls, all.columns.0@, types@),
            all_set_home(set@, a, u, parts, nulls),
            forall|j: int| 0 <= j < i ==> is_set(set@, meaning::stored(u, (#[trigger] all.columns.0@[j]).0@))
                || rests(a, u, parts, nulls, all.columns.0@[j].0@),
        decreases all.columns.0@.len() - i,
    ))]
    while i < all.columns.0.len() {
        let name = all.columns.0[i].0.as_str();
        let (from, to) = (of.column(name), all.column(name));
        proof! {
            lemma_known_at(all.columns.0@, name@);
            assert(u.known.contains_key(name@));
            assert(type_said(parts, nulls, name@, types@[i as int]));
        }
        let may = knows(of, name) || of.open;
        let value = match &types[i] {
            Types::Two => {
                let none = Term::constant(Constant::Missing);
                proof! { lemma_none_home(none, a, parts, nulls, name@); }
                Some(none)
            }
            _ if !may => None,
            Types::One if from.stored.as_str() == to.stored.as_str() => None,
            Types::One => {
                let there = Term::field(&from.stored, None);
                proof! { lemma_field_home(there, a, parts, nulls, name@); }
                Some(there)
            }
            Types::Open(why) => {
                let (there, none) = (Term::field(&from.stored, None), Term::constant(Constant::Missing));
                proof_decl! { let ghost (one, other) = (there, none); }
                let either = Term::open(why, there, none);
                proof! { lemma_open_home(either, *why, one, other, a, parts, nulls, name@); }
                Some(either)
            }
        };
        proof_decl! { let ghost before = set@; }
        if let Some(value) = value {
            set.push((to.stored, value));
        }
        proof! {
            if set@.len() > before.len() {
                assert(set@.last().0@ == meaning::stored(u, name@));
                assert(is_set(set@, meaning::stored(u, name@)));
            }
            assert forall|at: Text| is_set(before, at) implies is_set(set@, at) by {
                let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).0@ == at;
                assert(set@[k] == before[k]);
            }
            assert forall|k: int| 0 <= k < set@.len() implies exists|n: Text| #[trigger]
                u.known.contains_key(n) && (#[trigger] set@[k]).0@ == meaning::stored(u, n)
                    && gives_home(set@[k].1, a, parts, nulls, n) by {
                if k < before.len() {
                    assert(set@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|name: Text| #[trigger] u.known.contains_key(name) implies is_set(set@, meaning::stored(u, name))
            || rests(a, u, parts, nulls, name) by {
            lemma_known_at(all.columns.0@, name);
        }
    }
    set
}

/// Whether the rows of a union may have columns that no part names, whether those are
/// fields of ECS, and whether one is a `TS`.
#[verus_spec(r =>
    ensures
        r.0 == exists|i: int| 0 <= i < inputs@.len() && (#[trigger] cols_each(inputs@)[i]).open,
        r.0 ==> r.1 == forall|i: int| 0 <= i < inputs@.len() && (#[trigger] cols_each(inputs@)[i]).open
            ==> cols_each(inputs@)[i].ecs,
        r.2 == exists|i: int| 0 <= i < inputs@.len() && (#[trigger] inputs@[i]).1.series,
)]
fn flags(inputs: &[(Plan, Env)]) -> (bool, bool, bool) {
    let (mut open, mut ecs, mut series) = (false, true, false);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            open == exists|k: int| 0 <= k < i && (#[trigger] cols_each(inputs@)[k]).open,
            ecs == forall|k: int| 0 <= k < i && (#[trigger] cols_each(inputs@)[k]).open
                ==> cols_each(inputs@)[k].ecs,
            series == exists|k: int| 0 <= k < i && (#[trigger] inputs@[k]).1.series,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! {
            let all = cols_each(inputs@);
            assert(all[i as int] == cols_of(*env));
            assert(inputs@[i as int].1.series == env.series);
        }
        open = open || env.open;
        ecs = ecs && (env.ecs || !env.open);
        series = series || env.series;
        i += 1;
    }
    (open, ecs, series)
}

/// The columns of a union, in the order of their names.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] known_of(r.0@).contains_key(name) == exists|i: int|
            0 <= i < inputs@.len() && is_named(#[trigger] cols_each(inputs@)[i], name),
        forall|name: Text| #[trigger] known_of(r.0@).contains_key(name) ==> column_joins(
            cols_each(inputs@),
            !is_fork,
            name,
            known_of(r.0@)[name],
        ),
)]
fn columns_of(inputs: &[(Plan, Env)], is_fork: bool) -> Columns {
    let given = names_of(inputs);
    proof_decl! { let ghost (listed, all) = (given@, cols_each(inputs@)); }
    let names = in_order(given);
    let mut columns = Columns(Vec::new());
    proof! {
        reveal_with_fuel(known_of, 1);
        assert forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> exists|i: int|
            0 <= i < all.len() && is_named(#[trigger] all[i], name) by {
            assert(texts_in(listed).to_set().contains(name) == texts_in(listed).contains(name));
            assert(texts_in(names@).to_set().contains(name) == texts_in(names@).contains(name));
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == cols_each(inputs@),
            forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> exists|i: int|
                0 <= i < all.len() && is_named(#[trigger] all[i], name),
            forall|name: Text| #[trigger] known_of(columns.0@).contains_key(name) <==> exists|k: int|
                0 <= k < i && #[trigger] texts_in(names@)[k] == name,
            forall|name: Text| #[trigger] known_of(columns.0@).contains_key(name) ==> column_joins(
                all,
                !is_fork,
                name,
                known_of(columns.0@)[name],
            ),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof_decl! { let ghost before = known_of(columns.0@); }
        proof! {
            assert(texts_in(names@)[i as int] == name@);
            assert(texts_in(names@).contains(name@));
        }
        let next = if columns.get(name).is_none() {
            merged(inputs, name, is_fork)
        } else {
            None
        };
        if let Some(column) = next {
            columns.insert(name.to_owned(), column);
        }
        proof! {
            let after = known_of(columns.0@);
            assert forall|n: Text| #[trigger] after.contains_key(n) <==> exists|k: int|
                0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n by {
                assert(n != name@ ==> after.contains_key(n) == before.contains_key(n));
                if before.contains_key(n) {
                    let k = choose|k: int| 0 <= k < i && #[trigger] texts_in(names@)[k] == n;
                    assert(0 <= k < i + 1 && texts_in(names@)[k] == n);
                }
                if exists|k: int| 0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n {
                    let k = choose|k: int| 0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n;
                    assert(k < i || n == name@);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|n: Text| #[trigger] known_of(columns.0@).contains_key(n) == exists|i: int|
            0 <= i < all.len() && is_named(#[trigger] all[i], n) by {
            if texts_in(names@).contains(n) {
                let k = texts_in(names@).index_of(n);
                assert(texts_in(names@)[k] == n);
            }
        }
    }
    columns
}

/// The plans of the parts, each with its columns moved to where the union has them.
#[verus_spec(r =>
    with
        Ghost(nulls): Ghost<bool>,
    requires
        types_say(cols_each(inputs@), nulls, env.columns.0@, types@),
        !env.clock,
    ensures
        all_home(inputs@, r@, cols_of(*env), nulls),
)]
fn moved_plans(inputs: Vec<(Plan, Env)>, env: &Env, types: &[Types]) -> Vec<Plan> {
    let mut inputs = inputs;
    proof_decl! { let ghost (all, u) = (inputs@, cols_of(*env)); }
    let mut back: Vec<Plan> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            inputs@.len() + back@.len() == all.len(),
            inputs@ == all.take(inputs@.len() as int),
            u == cols_of(*env),
            types_say(cols_each(all), nulls, env.columns.0@, types@),
            !env.clock,
            forall|k: int| 0 <= k < back@.len() ==> moves_home(
                all[all.len() - 1 - k].0.formal(),
                (#[trigger] back@[k]).formal(),
                cols_each(all)[all.len() - 1 - k],
                u,
                cols_each(all),
                nulls,
            ),
        decreases inputs@.len(),
    ))]
    while !inputs.is_empty() {
        proof_decl! { let ghost left = inputs@; }
        if let Some((plan, of)) = inputs.pop() {
            proof! {
                let n = left.len() - 1;
                assert(left[n] == all[n]);
                assert(cols_each(all)[n] == cols_of(of));
                assert(inputs@ =~= all.take(n));
            }
            proof_decl! { let ghost input = plan; }
            proof_with! { Ghost(cols_each(all)), Ghost(nulls) }
            let set = moved(&of, env, types);
            proof_decl! { let ghost homes = set@; }
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            proof! {
                assert(sets_homes(homes, cols_of(of), u, cols_each(all), nulls));
                assert(moves_home(input.formal(), plan.formal(), cols_of(of), u, cols_each(all), nulls));
            }
            back.push(plan);
        }
    }
    let mut plans: Vec<Plan> = Vec::new();
    proof_decl! { let ghost turned = back@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plans@.len() + back@.len() == turned.len(),
            back@ == turned.take(back@.len() as int),
            forall|k: int| 0 <= k < plans@.len() ==> #[trigger] plans@[k] == turned[turned.len() - 1 - k],
        decreases back@.len(),
    ))]
    while !back.is_empty() {
        proof_decl! { let ghost left = back@; }
        if let Some(plan) = back.pop() {
            proof! {
                assert(left.last() == turned[left.len() - 1]);
                assert(back@ =~= turned.take(left.len() - 1));
            }
            plans.push(plan);
        }
    }
    proof! {
        assert forall|i: int| 0 <= i < all.len() implies moves_home(
            plans_each(all)[i].formal(),
            (#[trigger] plans@[i]).formal(),
            cols_each(all)[i],
            u,
            cols_each(all),
            nulls,
        ) by {
            assert(plans@[i] == turned[all.len() - 1 - i]);
        }
    }
    plans
}

#[verus_verify]
impl Lower<'_> {
    /// Which types the parts give each column of their union. Where only the mapping says
    /// one of two, whether they are the same is open, but in a `FORK`, which refuses two.
    #[verus_spec(r =>
        ensures
            types_say(cols_each(inputs@), !is_fork, columns.0@, r@),
    )]
    fn types_of(&self, inputs: &[(Plan, Env)], columns: &Columns, is_fork: bool) -> Vec<Types> {
        let mut types: Vec<Types> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns.0@.len(),
                types@.len() == i,
                forall|j: int| 0 <= j < i ==> type_said(
                    cols_each(inputs@),
                    !is_fork,
                    columns.0@[j].0@,
                    #[trigger] types@[j],
                ),
            decreases columns.0@.len() - i,
        ))]
        while i < columns.0.len() {
            let name = columns.0[i].0.as_str();
            let (two, unsaid) = differ(inputs, name);
            types.push(if is_fork {
                Types::One
            } else if two {
                Types::Two
            } else if unsaid && !is_metadata(name) {
                Types::Open(self.unknown("union", Some(name)))
            } else {
                Types::One
            });
            i += 1;
        }
        types
    }

    /// The rows of several inputs, each column under one name.
    #[verus_spec(r =>
        ensures
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
            final(self).env.series == exists|i: int|
                0 <= i < inputs@.len() && (#[trigger] inputs@[i]).1.series,
            inputs@.len() > 0 ==> unions(inputs@, cols_of(final(self).env), !is_fork, r.formal()),
    )]
    pub(super) fn united(&mut self, inputs: Vec<(Plan, Env)>, is_fork: bool) -> Plan {
        proof_decl! { let ghost given = inputs@; }
        let (open, ecs, series) = flags(&inputs);
        let columns = columns_of(&inputs, is_fork);
        let types = self.types_of(&inputs, &columns, is_fork);
        self.env = Env {
            columns,
            open,
            ecs,
            clock: false,
            series,
        };
        proof! { assert(joins_columns(cols_each(given), !is_fork, cols_of(self.env))); }
        proof_with! { Ghost(!is_fork) }
        let plans = moved_plans(inputs, &self.env, &types);
        let mut plans = plans;
        proof_decl! { let ghost all = plans@; }
        proof! { assert(all_home(given, all, cols_of(self.env), !is_fork)); }
        if plans.len() > 1 {
            return Plan::union(plans);
        }
        match plans.pop() {
            Some(only) => only,
            None => Plan::values(Vec::new(), Vec::new()),
        }
    }
}
