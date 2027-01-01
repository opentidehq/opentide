//! The rows of several parts under one set of columns: the inputs of a `FROM` with
//! subqueries, and the branches of a `FORK`.
//!
//! Verus: pending #5242
//!
//! Proved: where the parts know the columns alike (`united_proof::of_one_shape`), the plan
//! is the `union` of their plans, or the plan of the only one, and the query's columns
//! after it are those of each part. Of other parts nothing is said.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use super::coded::same_ty;
use super::columns::in_order;
#[cfg(verus_keep_ghost)]
use super::columns_proof::texts_in;
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, column_of, known_of, lemma_absent, lemma_first, named_type, said_single,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::united_proof::{alike, has, of_one_shape};
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Plan, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;

verus! {

/// The columns of each of some parts.
pub(super) open spec fn cols_each(inputs: Seq<(Plan, Env)>) -> Seq<meaning::Columns> {
    inputs.map_values(|i: (Plan, Env)| cols_of(i.1))
}

/// The plan of each of some parts.
pub(super) open spec fn plans_each(inputs: Seq<(Plan, Env)>) -> Seq<Plan> {
    inputs.map_values(|i: (Plan, Env)| i.0)
}

/// Whether the parts give each column one type, as far as the query says.
spec fn all_one(types: Seq<Types>) -> bool {
    forall|i: int| 0 <= i < types.len() ==> (#[trigger] types[i]) is One
}

/// Whether the columns of the first of some parts are so known.
spec fn known_as(known: Map<Text, meaning::Column>, first: meaning::Columns, name: Text) -> bool {
    has(first, name) && known[name] == (meaning::Column {
        stored: meaning::stored(first, name),
        ty: named_type(first, name),
        single: said_single(first, name),
    })
}

/// A name is known where a column of the list has it.
proof fn lemma_known_at(list: Seq<(String, Column)>, name: Text)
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
        r == has(cols_of(*env), name@),
)]
fn knows(env: &Env, name: &str) -> bool {
    env.columns.get(name).is_some() || (env.clock && name == "@timestamp")
}

/// The names that the parts have, some of them several times.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] texts_in(r@).contains(name) <==> exists|i: int|
            0 <= i < inputs@.len() && has(#[trigger] cols_each(inputs@)[i], name),
)]
fn names_of(inputs: &[(Plan, Env)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            forall|name: Text| #[trigger] texts_in(names@).contains(name) <==> exists|k: int|
                0 <= k < i && has(#[trigger] cols_each(inputs@)[k], name),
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
                0 <= k < i + 1 && has(#[trigger] all[k], name) by {
                lemma_known_at(env.columns.0@, name);
                if has(all[i as int], name) {
                    assert(texts_in(names@).contains(name));
                }
                if texts_in(before).contains(name) {
                    let k = choose|k: int| 0 <= k < i && has(#[trigger] all[k], name);
                    assert(0 <= k < i + 1 && has(all[k], name));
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

/// Whether `FROM … METADATA` gives a name.
// unproved(no-promise): only where the query says too little is it asked, and no proof reads it
#[verus_verify(external_body)]
fn is_metadata(name: &str) -> bool {
    METADATA.contains(&name)
}

/// Whether the parts give a column of a name two types, and whether one gives it a type and
/// another what the mapping says, or what this crate does not know. A part that has no such
/// column gives it none.
#[verus_spec(r =>
    ensures
        of_one_shape(cols_each(inputs@)) && has(cols_each(inputs@)[0], name@) ==> !r.0 && !r.1,
)]
fn differ(inputs: &[(Plan, Env)], name: &str) -> (bool, bool) {
    let mut first: Option<Ty> = None;
    let (mut two, mut unsaid) = (false, false);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            of_one_shape(cols_each(inputs@)) && has(cols_each(inputs@)[0], name@) ==> ({
                let ty = named_type(cols_each(inputs@)[0], name@);
                &&& !two
                &&& unsaid ==> ty is Unknown
                &&& first matches Some(t) ==> t == ty && !(ty is Unknown)
            }),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! {
            let all = cols_each(inputs@);
            assert(all[i as int] == cols_of(*env));
            if of_one_shape(all) {
                assert(alike(all[i as int], all[0]));
                assert(named_type(all[i as int], name@) == named_type(all[0], name@));
            }
        }
        if knows(env, name) || env.open {
            let ty = env.column(name).ty;
            if same_ty(ty, Ty::Unknown) {
                unsaid = true;
            } else if let Some(before) = first {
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
/// another name in the module, or an open part may have it, it is stored under its own; and
/// where the parts differ in the type, or an open union has it from some of them only, the
/// type is the mapping's to say. Two types that the query says make it null, but in a
/// `FORK`, which refuses them.
#[verus_spec(r =>
    ensures
        of_one_shape(cols_each(inputs@)) ==> ({
            let first = cols_each(inputs@)[0];
            &&& has(first, name@) == (r is Some)
            &&& r matches Some(c) ==> c.stored@ == meaning::stored(first, name@)
                && c.ty == named_type(first, name@) && c.one == said_single(first, name@)
        }),
)]
fn merged(inputs: &[(Plan, Env)], name: &str, open: bool, is_fork: bool) -> Option<Column> {
    let mut found: Option<Column> = None;
    let (mut each, mut same, mut typed, mut one) = (true, true, true, true);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            of_one_shape(cols_each(inputs@)) ==> ({
                let first = cols_each(inputs@)[0];
                &&& i > 0 ==> has(first, name@) == (found is Some)
                &&& i == 0 ==> found is None && each && same && typed && one
                &&& has(first, name@) ==> each
                &&& found matches Some(c) ==> c.stored@ == meaning::stored(first, name@)
                    && c.ty == named_type(first, name@) && c.one == said_single(first, name@)
                    && same && typed && one == c.one
            }),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! {
            let all = cols_each(inputs@);
            assert(all[i as int] == cols_of(*env));
            if of_one_shape(all) {
                assert(alike(all[i as int], all[0]));
                assert(has(all[i as int], name@) == has(all[0], name@));
                assert(meaning::stored(all[i as int], name@) == meaning::stored(all[0], name@));
                assert(named_type(all[i as int], name@) == named_type(all[0], name@));
                assert(said_single(all[i as int], name@) == said_single(all[0], name@));
            }
        }
        if knows(env, name) {
            let column = env.column(name);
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
    let sure = each || !open;
    let is_null = !is_fork && differ(inputs, name).0;
    Some(Column {
        stored: if same { first.stored } else { own },
        ty: if is_null {
            Ty::Null
        } else if typed && sure {
            first.ty
        } else {
            Ty::Unknown
        },
        one: one && sure,
    })
}

/// What a part has to set, so that each of its columns is where the union has it, and null
/// where the parts give it two types.
#[verus_spec(r =>
    requires
        types@.len() == all.columns.0@.len(),
    ensures
        alike(cols_of(*of), cols_of(*all)) && all_one(types@) ==> r@.len() == 0,
)]
fn moved(of: &Env, all: &Env, types: &[Types]) -> Vec<(String, Term)> {
    let mut set = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.columns.0@.len(),
            types@.len() == all.columns.0@.len(),
            alike(cols_of(*of), cols_of(*all)) && all_one(types@) ==> set@.len() == 0,
        decreases all.columns.0@.len() - i,
    ))]
    while i < all.columns.0.len() {
        let name = all.columns.0[i].0.as_str();
        let (from, to) = (of.column(name), all.column(name));
        let value = match &types[i] {
            Types::One if !knows(of, name) => None,
            Types::One => {
                proof! {
                    if alike(cols_of(*of), cols_of(*all)) {
                        assert(meaning::stored(cols_of(*of), name@) == meaning::stored(cols_of(*all), name@));
                    }
                }
                if from.stored.as_str() == to.stored.as_str() {
                    None
                } else {
                    Some(Term::field(&from.stored, None))
                }
            }
            Types::Two => Some(Term::constant(Constant::Missing)),
            Types::Open(_) if !knows(of, name) && !of.open => None,
            Types::Open(why) => Some(Term::open(
                why,
                Term::field(&from.stored, None),
                Term::constant(Constant::Missing),
            )),
        };
        if let Some(value) = value {
            set.push((to.stored, value));
        }
        i += 1;
    }
    set
}

/// Whether the rows of a union may have columns that no part names, whether those are
/// fields of ECS, and whether one is a `TS`.
#[verus_spec(r =>
    ensures
        of_one_shape(cols_each(inputs@)) ==> r.0 == cols_each(inputs@)[0].open && (r.0 && r.1)
            == cols_each(inputs@)[0].ecs,
        r.2 == exists|i: int| 0 <= i < inputs@.len() && (#[trigger] inputs@[i]).1.series,
)]
fn flags(inputs: &[(Plan, Env)]) -> (bool, bool, bool) {
    let (mut open, mut ecs, mut series) = (false, true, false);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            of_one_shape(cols_each(inputs@)) ==> (i == 0 ==> !open && ecs) && (i > 0 ==> open
                == cols_each(inputs@)[0].open && (open && ecs) == cols_each(inputs@)[0].ecs),
            series == exists|k: int| 0 <= k < i && (#[trigger] inputs@[k]).1.series,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        let env = &inputs[i].1;
        proof! {
            let all = cols_each(inputs@);
            assert(all[i as int] == cols_of(*env));
            if of_one_shape(all) {
                assert(alike(all[i as int], all[0]));
            }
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
        of_one_shape(cols_each(inputs@)) ==> forall|name: Text|
            {
                let first = cols_each(inputs@)[0];
                &&& #[trigger] known_of(r.0@).contains_key(name) == has(first, name)
                &&& has(first, name) ==> known_as(known_of(r.0@), first, name)
            },
)]
fn columns_of(inputs: &[(Plan, Env)], open: bool, is_fork: bool) -> Columns {
    let given = names_of(inputs);
    proof_decl! { let ghost all = given@; }
    let names = in_order(given);
    let mut columns = Columns(Vec::new());
    proof! { reveal_with_fuel(known_of, 1); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            of_one_shape(cols_each(inputs@)) ==> forall|name: Text|
                {
                    let first = cols_each(inputs@)[0];
                    &&& #[trigger] known_of(columns.0@).contains_key(name) <==> has(first, name)
                        && exists|k: int| 0 <= k < i && #[trigger] texts_in(names@)[k] == name
                    &&& known_of(columns.0@).contains_key(name) ==> known_as(
                        known_of(columns.0@),
                        first,
                        name,
                    )
                },
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof_decl! { let ghost before = known_of(columns.0@); }
        let next = if columns.get(name).is_none() {
            merged(inputs, name, open, is_fork)
        } else {
            None
        };
        if let Some(column) = next {
            columns.insert(name.to_owned(), column);
        }
        proof! {
            if of_one_shape(cols_each(inputs@)) {
                let first = cols_each(inputs@)[0];
                let after = known_of(columns.0@);
                assert(texts_in(names@)[i as int] == name@);
                assert forall|n: Text| {
                    &&& #[trigger] after.contains_key(n) <==> has(first, n)
                        && exists|k: int| 0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n
                    &&& after.contains_key(n) ==> known_as(after, first, n)
                } by {
                    assert(n != name@ ==> after.contains_key(n) == before.contains_key(n));
                    if exists|k: int| 0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n {
                        let k = choose|k: int| 0 <= k < i + 1 && #[trigger] texts_in(names@)[k] == n;
                        assert(k < i || n == name@);
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        let cols = cols_each(inputs@);
        if of_one_shape(cols) {
            assert forall|n: Text| has(cols[0], n) implies exists|k: int|
                0 <= k < names@.len() && #[trigger] texts_in(names@)[k] == n by {
                assert(0 <= 0 < inputs@.len() && has(cols[0], n));
                assert(texts_in(all).contains(n));
                assert(texts_in(all).to_set().contains(n));
                assert(texts_in(names@).to_set().contains(n));
                assert(texts_in(names@).contains(n));
            }
        }
    }
    columns
}

/// The plans of the parts, each with its columns moved to where the union has them.
#[verus_spec(r =>
    requires
        types@.len() == env.columns.0@.len(),
    ensures
        r@.len() == inputs@.len(),
        (forall|i: int| 0 <= i < inputs@.len() ==> alike(#[trigger] cols_each(inputs@)[i], cols_of(*env))) && all_one(types@)
            ==> r@ == plans_each(inputs@),
)]
fn moved_plans(inputs: Vec<(Plan, Env)>, env: &Env, types: &[Types]) -> Vec<Plan> {
    let mut inputs = inputs;
    proof_decl! { let ghost all = inputs@; }
    let mut back: Vec<Plan> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            inputs@.len() + back@.len() == all.len(),
            inputs@ == all.take(inputs@.len() as int),
            types@.len() == env.columns.0@.len(),
            (forall|i: int| 0 <= i < all.len() ==> alike(#[trigger] cols_each(all)[i], cols_of(*env)))
                && all_one(types@)
                ==> forall|k: int| 0 <= k < back@.len() ==> #[trigger] back@[k] == all[all.len() - 1 - k].0,
        decreases inputs@.len(),
    ))]
    while !inputs.is_empty() {
        proof_decl! { let ghost left = inputs@; }
        if let Some((plan, of)) = inputs.pop() {
            let set = moved(&of, env, types);
            proof! {
                let n = left.len() - 1;
                assert(left[n] == all[n]);
                assert(cols_each(all)[n] == cols_of(of));
                assert(inputs@ =~= all.take(n));
            }
            back.push(if set.is_empty() { plan } else { plan.map(set) });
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
        if all_one(types@) && forall|i: int|
            0 <= i < all.len() ==> alike(#[trigger] cols_each(all)[i], cols_of(*env)) {
            assert(plans@ =~= plans_each(all));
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
            r@.len() == columns.0@.len(),
            of_one_shape(cols_each(inputs@)) && (forall|name: Text| #[trigger]
                known_of(columns.0@).contains_key(name) ==> has(cols_each(inputs@)[0], name))
                ==> all_one(r@),
    )]
    fn types_of(&self, inputs: &[(Plan, Env)], columns: &Columns, is_fork: bool) -> Vec<Types> {
        let mut types: Vec<Types> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns.0@.len(),
                types@.len() == i,
                of_one_shape(cols_each(inputs@)) && (forall|name: Text| #[trigger]
                    known_of(columns.0@).contains_key(name) ==> has(cols_each(inputs@)[0], name))
                    ==> all_one(types@),
            decreases columns.0@.len() - i,
        ))]
        while i < columns.0.len() {
            let name = columns.0[i].0.as_str();
            proof! { lemma_known_at(columns.0@, name@); }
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
            of_one_shape(cols_each(inputs@)) ==> {
                &&& forall|i: int| 0 <= i < inputs@.len() ==> alike(
                    #[trigger] cols_each(inputs@)[i],
                    cols_of(final(self).env),
                )
                &&& inputs@.len() == 1 ==> r == inputs@[0].0
                &&& inputs@.len() > 1 ==> is_node(
                    r.formal(),
                    "union"@,
                    seq![("inputs"@, each(plans_each(inputs@)))],
                )
            },
    )]
    pub(super) fn united(&mut self, inputs: Vec<(Plan, Env)>, is_fork: bool) -> Plan {
        proof_decl! { let ghost (given, before) = (inputs@, *self); }
        let (open, ecs, series) = flags(&inputs);
        let columns = columns_of(&inputs, open, is_fork);
        let types = self.types_of(&inputs, &columns, is_fork);
        self.env = Env {
            columns,
            open,
            ecs,
            clock: false,
            series,
        };
        proof! {
            let all = cols_each(given);
            if of_one_shape(all) {
                lemma_as_first(all[0], cols_of(self.env));
                assert forall|i: int| 0 <= i < all.len() implies alike(
                    #[trigger] all[i],
                    cols_of(self.env),
                ) by {
                    lemma_alike_through(all[i], all[0], cols_of(self.env));
                }
            }
        }
        let mut plans = moved_plans(inputs, &self.env, &types);
        if plans.len() > 1 {
            return Plan::union(plans);
        }
        match plans.pop() {
            Some(only) => only,
            None => Plan::values(Vec::new(), Vec::new()),
        }
    }
}

verus! {

/// Columns that are each set as a part knows them are known as the part knows them.
proof fn lemma_as_first(first: meaning::Columns, after: meaning::Columns)
    requires
        after.open == first.open,
        after.ecs == first.ecs,
        !after.clock,
        forall|name: Text|
            {
                &&& #[trigger] after.known.contains_key(name) == has(first, name)
                &&& has(first, name) ==> known_as(after.known, first, name)
            },
    ensures
        alike(first, after),
{
    assert forall|name: Text|
        {
            &&& #[trigger] has(first, name) == has(after, name)
            &&& meaning::stored(first, name) == meaning::stored(after, name)
            &&& named_type(first, name) == named_type(after, name)
            &&& said_single(first, name) == said_single(after, name)
        } by {
        assert(after.known.contains_key(name) == has(first, name));
    }
    assert forall|name: Text| #[trigger]
        meaning::stored(first, name) == meaning::stored(after, name) by {
        assert(has(first, name) == has(after, name));
    }
    assert forall|name: Text| #[trigger] named_type(first, name) == named_type(after, name) by {
        assert(has(first, name) == has(after, name));
    }
    assert forall|name: Text| #[trigger] said_single(first, name) == said_single(after, name) by {
        assert(has(first, name) == has(after, name));
    }
}

/// What is known as by one that is known as by another.
proof fn lemma_alike_through(a: meaning::Columns, b: meaning::Columns, c: meaning::Columns)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
    assert forall|name: Text| #[trigger] has(a, name) == has(c, name) by {
        assert(has(b, name) == has(c, name));
    }
    assert forall|name: Text| #[trigger] meaning::stored(a, name) == meaning::stored(c, name) by {
        assert(meaning::stored(b, name) == meaning::stored(c, name));
    }
    assert forall|name: Text| #[trigger] named_type(a, name) == named_type(c, name) by {
        assert(named_type(b, name) == named_type(c, name));
    }
    assert forall|name: Text| #[trigger] said_single(a, name) == said_single(c, name) by {
        assert(said_single(b, name) == said_single(c, name));
    }
}

} // verus!
